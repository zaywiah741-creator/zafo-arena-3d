'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const PORT = Number(process.env.PORT || 3000);
const PUBLIC_DIR = path.join(__dirname, 'public');
const TICK_HZ = 20;
const ARENA_HALF = 40;
const MAX_HP = 100;
const MAX_EN = 100;

// Hand-crafted symmetrical spawn points around the 4 corner bastions & lanes
const SPAWN_POINTS = [
  { x: -24, z: -24, yaw: Math.PI * 0.25 },
  { x:  24, z:  24, yaw: -Math.PI * 0.75 },
  { x:  24, z: -24, yaw: -Math.PI * 0.25 },
  { x: -24, z:  24, yaw: Math.PI * 0.75 },
  { x:   0, z: -28, yaw: 0 },
  { x:   0, z:  28, yaw: Math.PI },
  { x: -28, z:   0, yaw: Math.PI * 0.5 },
  { x:  28, z:   0, yaw: -Math.PI * 0.5 },
];

const HEAL_PADS = [
  { x: -20, z: 0, r: 3.4 },
  { x:  20, z: 0, r: 3.4 },
];

const COLORS = [
  [0.20, 0.65, 1.00], // electric blue
  [0.98, 0.30, 0.32], // crimson red
  [0.18, 0.86, 0.48], // emerald green
  [0.98, 0.75, 0.16], // gold
  [0.72, 0.38, 1.00], // violet
  [1.00, 0.50, 0.18], // orange
];

function getArenaHeight(x, z) {
  const ax = Math.abs(x), az = Math.abs(z);
  let h = 0;

  // Central octagonal raised plaza (radius ~10.5)
  const octDist = Math.max(ax, az, (ax + az) * 0.7071);
  if (octDist <= 8.5) {
    h = 2.4;
  } else if (octDist < 13.5) {
    // 4 wide ramps on N, S, E, W axes
    const onNS = ax < 3.4;
    const onEW = az < 3.4;
    if (onNS || onEW) {
      const d = onNS ? az : ax;
      if (d <= 8.5) h = 2.4;
      else if (d < 13.5) h = 2.4 * (1 - (d - 8.5) / 5.0);
    }
  }

  // 4 symmetrical corner bastion platforms
  const bx = Math.abs(ax - 28), bz = Math.abs(az - 28);
  if (bx < 6.0 && bz < 6.0) {
    h = Math.max(h, 3.0);
  } else {
    // Inner ramp facing center for each corner tower
    const rx = Math.abs(ax - 22), rz = Math.abs(az - 22);
    const diag = (ax + az) * 0.7071;
    if (diag > 30.5 && diag < 37.0 && Math.abs(ax - az) < 2.8) {
      const t = (diag - 30.5) / (37.0 - 30.5);
      h = Math.max(h, 3.0 * t);
    }
    if (rx < 1.8 && bz < 5.0 && ax < 22) { /* side margin */ }
    if (rz < 1.8 && bx < 5.0 && az < 22) { /* side margin */ }
  }
  return h;
}

// ==================== ZERO-DEP RFC6455 WEBSOCKET ====================
function wsAcceptKey(key) {
  return crypto
    .createHash('sha1')
    .update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11')
    .digest('base64');
}

function encodeWsFrame(str) {
  const payload = Buffer.from(str, 'utf8');
  const len = payload.length;
  let header;
  if (len < 126) {
    header = Buffer.alloc(2);
    header[0] = 0x81; // FIN + text
    header[1] = len;
  } else if (len < 65536) {
    header = Buffer.alloc(4);
    header[0] = 0x81;
    header[1] = 126;
    header.writeUInt16BE(len, 2);
  } else {
    header = Buffer.alloc(10);
    header[0] = 0x81;
    header[1] = 127;
    header.writeBigUInt64BE(BigInt(len), 2);
  }
  return Buffer.concat([header, payload]);
}

function decodeWsFrames(buffer, onMessage) {
  let offset = 0;
  while (offset + 2 <= buffer.length) {
    const b0 = buffer[offset];
    const b1 = buffer[offset + 1];
    const opcode = b0 & 0x0f;
    const masked = (b1 & 0x80) !== 0;
    let payloadLen = b1 & 0x7f;
    let hdrLen = 2;

    if (payloadLen === 126) {
      if (offset + 4 > buffer.length) break;
      payloadLen = buffer.readUInt16BE(offset + 2);
      hdrLen = 4;
    } else if (payloadLen === 127) {
      if (offset + 10 > buffer.length) break;
      payloadLen = Number(buffer.readBigUInt64BE(offset + 2));
      hdrLen = 10;
    }

    const maskLen = masked ? 4 : 0;
    const totalLen = hdrLen + maskLen + payloadLen;
    if (offset + totalLen > buffer.length) break;

    const payload = Buffer.alloc(payloadLen);
    if (masked) {
      const maskStart = offset + hdrLen;
      const dataStart = maskStart + 4;
      for (let i = 0; i < payloadLen; i++) {
        payload[i] = buffer[dataStart + i] ^ buffer[maskStart + (i & 3)];
      }
    } else {
      buffer.copy(payload, 0, offset + hdrLen, offset + hdrLen + payloadLen);
    }
    offset += totalLen;

    if (opcode === 0x8) return { close: true, rest: Buffer.alloc(0) };
    if (opcode === 0x1) onMessage(payload.toString('utf8'));
  }
  return { close: false, rest: buffer.slice(offset) };
}

// ==================== GAME STATE ====================
let nextId = 1;
let botsEnabled = true;
const players = new Map(); // id -> state
const sockets = new Map(); // id -> { socket, send }
const projectiles = [];    // { id, ownerId, x, y, z, vx, vy, vz, life, col }
let nextProjId = 1;

function randomSpawn(idx) {
  const s = SPAWN_POINTS[idx % SPAWN_POINTS.length];
  return { x: s.x, y: getArenaHeight(s.x, s.z), z: s.z, yaw: s.yaw };
}

function broadcast(obj) {
  const raw = encodeWsFrame(JSON.stringify(obj));
  for (const ws of sockets.values()) {
    try { ws.socket.write(raw); } catch (_) {}
  }
}

function sendEvent(type, data) {
  broadcast({ type, ...data });
}

function addBot(name, idx) {
  const id = 'bot_' + (nextId++);
  const sp = randomSpawn(idx);
  players.set(id, {
    id,
    name,
    isBot: true,
    colorIdx: idx % COLORS.length,
    x: sp.x, y: sp.y, z: sp.z,
    yaw: sp.yaw,
    speed: 0,
    grounded: true,
    hp: MAX_HP,
    energy: MAX_EN,
    shielding: false,
    attacking: 0,
    dashing: 0,
    dead: false,
    respawnTimer: 0,
    kills: 0,
    deaths: 0,
    lastHitBy: null,
    // Bot AI timers
    aiAtkCd: 1.0 + Math.random(),
    aiBlastCd: 2.5 + Math.random() * 2,
    aiStrafeDir: Math.random() < 0.5 ? 1 : -1,
    aiStrafeTimer: 2,
  });
}

function syncBots() {
  const currentBots = [...players.values()].filter(p => p.isBot);
  if (botsEnabled && currentBots.length < 2) {
    if (!currentBots.some(b => b.name === 'Bot-Alpha')) addBot('Bot-Alpha', 1);
    if (!currentBots.some(b => b.name === 'Bot-Omega')) addBot('Bot-Omega', 2);
  } else if (!botsEnabled && currentBots.length > 0) {
    for (const b of currentBots) players.delete(b.id);
  }
}
syncBots();

function applyDamage(target, attacker, dmg, kx, kz, source) {
  if (!target || target.dead) return;
  const blocked = target.shielding && target.energy > 5;
  const finalDmg = blocked ? Math.round(dmg * 0.35) : dmg;
  if (blocked) target.energy = Math.max(0, target.energy - 10);

  target.hp = Math.max(0, target.hp - finalDmg);
  target.lastHitBy = attacker ? attacker.id : null;

  sendEvent('hit', {
    targetId: target.id,
    attackerId: attacker ? attacker.id : null,
    dmg: finalDmg,
    blocked,
    x: target.x,
    y: target.y + 1.5,
    z: target.z,
    kx, kz,
    source,
  });

  if (target.hp <= 0) {
    target.dead = true;
    target.respawnTimer = 3.0;
    target.deaths++;
    if (attacker && attacker.id !== target.id) attacker.kills++;
    sendEvent('kill', {
      killerId: attacker ? attacker.id : null,
      killerName: attacker ? attacker.name : 'الحلبة',
      victimId: target.id,
      victimName: target.name,
      source,
    });
  }
}

function respawnPlayer(p) {
  const sp = randomSpawn(Math.floor(Math.random() * SPAWN_POINTS.length));
  p.x = sp.x; p.y = sp.y; p.z = sp.z; p.yaw = sp.yaw;
  p.hp = MAX_HP;
  p.energy = MAX_EN;
  p.dead = false;
  p.shielding = false;
  p.attacking = 0;
  p.dashing = 0;
  sendEvent('respawn', { id: p.id, x: p.x, y: p.y, z: p.z, yaw: p.yaw });
}

function handleAttackAction(attacker) {
  if (!attacker || attacker.dead) return;
  attacker.attacking = 0.36;
  const fx = Math.sin(attacker.yaw), fz = Math.cos(attacker.yaw);
  for (const target of players.values()) {
    if (target.id === attacker.id || target.dead) continue;
    const dx = target.x - attacker.x;
    const dz = target.z - attacker.z;
    const dy = Math.abs(target.y - attacker.y);
    const dist = Math.hypot(dx, dz);
    if (dist < 3.6 && dy < 2.8) {
      const dot = dist > 0.01 ? (dx * fx + dz * fz) / dist : 1;
      if (dot > 0.15 || dist < 1.6) {
        const kx = dist > 0.01 ? (dx / dist) * 7.5 : fx * 7.5;
        const kz = dist > 0.01 ? (dz / dist) * 7.5 : fz * 7.5;
        applyDamage(target, attacker, 24, kx, kz, 'slash');
      }
    }
  }
}

function handleBlastAction(attacker, dirX, dirY, dirZ) {
  if (!attacker || attacker.dead || attacker.energy < 22) return;
  attacker.energy -= 22;
  const fx = dirX ?? Math.sin(attacker.yaw);
  const fy = dirY ?? 0.0;
  const fz = dirZ ?? Math.cos(attacker.yaw);
  const len = Math.hypot(fx, fy, fz) || 1;
  const speed = 26;
  projectiles.push({
    id: nextProjId++,
    ownerId: attacker.id,
    x: attacker.x + (fx / len) * 1.1,
    y: attacker.y + 1.35,
    z: attacker.z + (fz / len) * 1.1,
    vx: (fx / len) * speed,
    vy: (fy / len) * speed,
    vz: (fz / len) * speed,
    life: 1.8,
    col: COLORS[attacker.colorIdx % COLORS.length],
  });
}

// ==================== MAIN TICK LOOP ====================
let lastTick = Date.now();
setInterval(() => {
  const now = Date.now();
  const dt = Math.min(0.08, (now - lastTick) / 1000);
  lastTick = now;

  // Update players (respawns, energy regen, healing pads, bot AI)
  for (const p of players.values()) {
    if (p.dead) {
      p.respawnTimer -= dt;
      if (p.respawnTimer <= 0) respawnPlayer(p);
      continue;
    }

    p.attacking = Math.max(0, p.attacking - dt);
    p.dashing = Math.max(0, p.dashing - dt);

    if (p.shielding) {
      p.energy = Math.max(0, p.energy - 14 * dt);
      if (p.energy <= 0) p.shielding = false;
    } else {
      p.energy = Math.min(MAX_EN, p.energy + 18 * dt);
    }

    // Healing pads
    for (const pad of HEAL_PADS) {
      if (Math.hypot(p.x - pad.x, p.z - pad.z) < pad.r && p.hp < MAX_HP) {
        p.hp = Math.min(MAX_HP, p.hp + 16 * dt);
      }
    }

    // Bot AI (fights nearest living player or bot)
    if (p.isBot) {
      p.aiAtkCd -= dt;
      p.aiBlastCd -= dt;
      p.aiStrafeTimer -= dt;
      if (p.aiStrafeTimer <= 0) {
        p.aiStrafeTimer = 1.6 + Math.random() * 1.8;
        p.aiStrafeDir = Math.random() < 0.5 ? 1 : -1;
      }
      let target = null, bestD = 999;
      for (const other of players.values()) {
        if (other.id === p.id || other.dead) continue;
        // Prefer human players slightly for lively PvP testing
        const d = Math.hypot(other.x - p.x, other.z - p.z) * (other.isBot ? 1.25 : 0.85);
        if (d < bestD) { bestD = d; target = other; }
      }
      if (target) {
        const dx = target.x - p.x, dz = target.z - p.z;
        const dist = Math.hypot(dx, dz) || 1;
        p.yaw = Math.atan2(dx, dz);
        let moveX = 0, moveZ = 0;
        const speed = p.hp < 28 ? 5.2 : 6.4;
        if (p.hp < 28) {
          // Seek nearest heal pad when low
          let np = HEAL_PADS[0];
          if (Math.hypot(p.x - HEAL_PADS[1].x, p.z - HEAL_PADS[1].z) < Math.hypot(p.x - np.x, p.z - np.z)) np = HEAL_PADS[1];
          const hx = np.x - p.x, hz = np.z - p.z, hd = Math.hypot(hx, hz) || 1;
          moveX = hx / hd; moveZ = hz / hd;
        } else if (dist > 3.2) {
          moveX = (dx / dist) * 0.85 + (-dz / dist) * 0.38 * p.aiStrafeDir;
          moveZ = (dz / dist) * 0.85 + (dx / dist) * 0.38 * p.aiStrafeDir;
        } else {
          moveX = (-dz / dist) * 0.8 * p.aiStrafeDir;
          moveZ = (dx / dist) * 0.8 * p.aiStrafeDir;
        }
        p.x = Math.max(-ARENA_HALF + 2, Math.min(ARENA_HALF - 2, p.x + moveX * speed * dt));
        p.z = Math.max(-ARENA_HALF + 2, Math.min(ARENA_HALF - 2, p.z + moveZ * speed * dt));
        p.y = getArenaHeight(p.x, p.z);
        p.speed = Math.hypot(moveX, moveZ) * speed;
        p.shielding = p.hp < 45 && dist < 4.5 && p.energy > 30;

        if (dist < 3.4 && p.aiAtkCd <= 0) {
          p.aiAtkCd = 0.95 + Math.random() * 0.55;
          handleAttackAction(p);
        } else if (dist > 5.5 && dist < 24 && p.aiBlastCd <= 0 && p.energy >= 28) {
          p.aiBlastCd = 2.6 + Math.random() * 1.8;
          handleBlastAction(p, dx / dist, 0.0, dz / dist);
        }
      }
    }
  }

  // Update projectiles
  for (let i = projectiles.length - 1; i >= 0; i--) {
    const pr = projectiles[i];
    pr.life -= dt;
    pr.x += pr.vx * dt;
    pr.y += pr.vy * dt;
    pr.z += pr.vz * dt;
    const hitWall = Math.abs(pr.x) > ARENA_HALF || Math.abs(pr.z) > ARENA_HALF;
    if (pr.life <= 0 || hitWall) {
      projectiles.splice(i, 1);
      continue;
    }
    let exploded = false;
    for (const target of players.values()) {
      if (target.id === pr.ownerId || target.dead) continue;
      const d = Math.hypot(target.x - pr.x, (target.y + 1.15) - pr.y, target.z - pr.z);
      if (d < 1.35) {
        const owner = players.get(pr.ownerId);
        const plen = Math.hypot(pr.vx, pr.vz) || 1;
        applyDamage(target, owner, 20, (pr.vx / plen) * 6.0, (pr.vz / plen) * 6.0, 'blast');
        exploded = true;
        break;
      }
    }
    if (exploded) projectiles.splice(i, 1);
  }

  // Broadcast snapshot
  if (sockets.size > 0) {
    const snap = {
      type: 'state',
      t: now,
      botsEnabled,
      players: [...players.values()].map(p => ({
        id: p.id,
        name: p.name,
        isBot: p.isBot,
        colorIdx: p.colorIdx,
        x: +p.x.toFixed(2),
        y: +p.y.toFixed(2),
        z: +p.z.toFixed(2),
        yaw: +p.yaw.toFixed(2),
        speed: +p.speed.toFixed(2),
        grounded: p.grounded,
        hp: Math.round(p.hp),
        en: Math.round(p.energy),
        sh: p.shielding ? 1 : 0,
        atk: p.attacking > 0 ? 1 : 0,
        dsh: p.dashing > 0 ? 1 : 0,
        cl: p.climbing ? 1 : 0,
        dead: p.dead ? 1 : 0,
        k: p.kills,
        d: p.deaths,
      })),
      projectiles: projectiles.map(pr => ({
        id: pr.id,
        x: +pr.x.toFixed(2),
        y: +pr.y.toFixed(2),
        z: +pr.z.toFixed(2),
        col: pr.col,
      })),
    };
    broadcast(snap);
  }
}, Math.round(1000 / TICK_HZ));

// ==================== HTTP + WS SERVER ====================
const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.js': 'application/javascript; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.png': 'image/png',
  '.svg': 'image/svg+xml',
};

const server = http.createServer((req, res) => {
  const urlPath = (req.url || '/').split('?')[0];
  if (urlPath === '/api/status') {
    res.writeHead(200, { 'Content-Type': 'application/json; charset=utf-8' });
    res.end(JSON.stringify({
      ok: true,
      name: 'ZAFO ARENA 3D Multiplayer Server',
      players: players.size,
      humans: sockets.size,
      botsEnabled,
      projectiles: projectiles.length,
    }));
    return;
  }

  let filePath = path.join(PUBLIC_DIR, urlPath === '/' ? 'index.html' : urlPath);
  if (!filePath.startsWith(PUBLIC_DIR)) {
    res.writeHead(403); res.end('Forbidden'); return;
  }
  fs.readFile(filePath, (err, data) => {
    if (err) {
      res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
      res.end('Not found');
      return;
    }
    const ext = path.extname(filePath);
    res.writeHead(200, { 'Content-Type': MIME[ext] || 'application/octet-stream' });
    res.end(data);
  });
});

server.on('upgrade', (req, socket) => {
  const key = req.headers['sec-websocket-key'];
  if (!key) { socket.destroy(); return; }
  const accept = wsAcceptKey(key);
  socket.write(
    'HTTP/1.1 101 Switching Protocols\r\n' +
    'Upgrade: websocket\r\n' +
    'Connection: Upgrade\r\n' +
    `Sec-WebSocket-Accept: ${accept}\r\n\r\n`
  );

  const id = 'p_' + (nextId++);
  const colorIdx = (nextId - 1) % COLORS.length;
  const sp = randomSpawn(sockets.size);
  const player = {
    id,
    name: `Zafo-${sockets.size + 1}`,
    isBot: false,
    colorIdx,
    x: sp.x, y: sp.y, z: sp.z,
    yaw: sp.yaw,
    speed: 0,
    grounded: true,
    hp: MAX_HP,
    energy: MAX_EN,
    shielding: false,
    attacking: 0,
    dashing: 0,
    climbing: false,
    dead: false,
    respawnTimer: 0,
    kills: 0,
    deaths: 0,
  };
  players.set(id, player);

  const send = (obj) => {
    try { socket.write(encodeWsFrame(JSON.stringify(obj))); } catch (_) {}
  };
  sockets.set(id, { socket, send });

  send({ type: 'welcome', id, x: player.x, y: player.y, z: player.z, yaw: player.yaw, colorIdx, name: player.name });
  sendEvent('sys', { text: `🟢 دخل ${player.name} إلى الحلبة` });

  let recvBuf = Buffer.alloc(0);
  socket.on('data', (chunk) => {
    recvBuf = Buffer.concat([recvBuf, chunk]);
    const res = decodeWsFrames(recvBuf, (text) => {
      let msg;
      try { msg = JSON.parse(text); } catch (_) { return; }
      const p = players.get(id);
      if (!p) return;
      if (msg.type === 'move' && !p.dead) {
        p.x = Math.max(-ARENA_HALF + 1, Math.min(ARENA_HALF - 1, Number(msg.x) || 0));
        p.y = Math.max(-2, Math.min(20, Number(msg.y) || 0));
        p.z = Math.max(-ARENA_HALF + 1, Math.min(ARENA_HALF - 1, Number(msg.z) || 0));
        p.yaw = Number(msg.yaw) || 0;
        p.speed = Math.max(0, Math.min(20, Number(msg.speed) || 0));
        p.grounded = !!msg.grounded;
        p.shielding = !!msg.sh && p.energy > 2;
        p.climbing = !!msg.cl;
        if (msg.dsh) p.dashing = 0.25;
      } else if (msg.type === 'attack') {
        handleAttackAction(p);
      } else if (msg.type === 'blast') {
        handleBlastAction(p, msg.dx, msg.dy, msg.dz);
      } else if (msg.type === 'name' && typeof msg.name === 'string') {
        const clean = msg.name.trim().slice(0, 14);
        if (clean) p.name = clean;
      } else if (msg.type === 'toggleBots') {
        botsEnabled = !botsEnabled;
        syncBots();
        sendEvent('sys', { text: botsEnabled ? '🤖 تم تفعيل البوتات للتدريب' : '👤 تم إخفاء البوتات (PvP فقط)' });
      } else if (msg.type === 'ping') {
        send({ type: 'pong', t: msg.t });
      }
    });
    recvBuf = res.rest;
    if (res.close) socket.end();
  });

  const cleanup = () => {
    const p = players.get(id);
    sockets.delete(id);
    players.delete(id);
    if (p) sendEvent('sys', { text: `🔴 غادر ${p.name} الحلبة` });
  };
  socket.on('close', cleanup);
  socket.on('error', cleanup);
});

server.listen(PORT, '0.0.0.0', () => {
  console.log(`ZAFO ARENA 3D server running at http://localhost:${PORT}`);
});
