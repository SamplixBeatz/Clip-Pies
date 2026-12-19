// clip_pies.js  -  jsui fuer Max for Live  (v13)
// Zeigt fuer die ersten 8 Tracks den Fortschritt des laufenden Clips als schrumpfendes
// Kuchendiagramm (Trackfarbe, Trackname oben, Clip-Laenge in Bars unten).
// Das Device darf auf beliebigem Track liegen (auch Master): alle Pfade sind absolut.
//
// Outlets:
//   0 -> [thispatcher]   (window flags ... / window exec)
//   1 -> [s pies_win]    ("open" / "close" fuer [pcontrol] im Hauptpatch)
//   2 -> [s pies_pos]    ("x" / "y" / "w" / "h": Fensterposition, wird im Device gespeichert)
//
// Messages (alle ueber [r pies_cmd]):
//   bang / init     -> LiveAPI starten (von live.thisdevice, via deferlow)
//   mode 0|1        -> 0 = Fortschritt ueber die gesamte Clip-Loop, 1 = ein Kreis = ein Bar
//   resolution 0-3  -> 0 = 1/4 Bar (Standard), 1 = 1/8, 2 = 1/16, 3 = kontinuierlich
//   pulse 0|1       -> Puls im 1/4-Bar-Takt (Standard: 1)
//   winscale 0-3    -> Fenstergroesse 75 % / 100 % / 150 % / 200 %
//   tracks 1-24     -> Anzahl Kuchendiagramme (Standard 8); Fensterbreite passt sich an
//   resetpos        -> Fensterposition zuruecksetzen (100/100)
//   count 0|1       -> Mitzaehlen 1-2-3-4 in der Kreismitte, im Takt des Pulses (Standard: 1)
//   togglewin       -> Fenster ein-/ausblenden (erkennt auch das Schliessen ueber den roten Punkt)
//   toggletitle     -> Titelleiste zeigen / verbergen
//   stop            -> Polling anhalten
//
// Skalierung und Position (gleiches Verfahren wie RandomLiveSet):
// Das Fenster ist frei ziehbar (Flag "grow"). Steht die Groesse kurz still (Maus losgelassen),
// wird das Fenster auf das feste Seitenverhaeltnis gebracht. Position und Skalierung werden
// global in "clip_pies_window.txt" (neben dem .amxd) gespeichert und beim Oeffnen wiederhergestellt.

autowatch = 1;
inlets = 1;
outlets = 3;

mgraphics.init();
mgraphics.relative_coords = 0;
mgraphics.autofill = 0;

var MAX_TRACKS = 24;      // maximale Anzahl Kuchendiagramme
var numTracks = 8;        // aktuelle Anzahl (Standard 8, einstellbar 1-24)
var CELL_W = 95;          // Spaltenbreite bei 100 % (entspricht einer Ableton-Trackspalte)
var META_EVERY = 20;      // Trackliste, Name, Farbe, Taktart, Clip-Eckdaten alle 20 Polls (~0.5 s)
var WIN_EVERY = 4;        // Fenstergroesse / -sichtbarkeit alle 4 Polls (~0.1 s)
var BASE_W = 760;         // Entwurfsbreite = CELL_W * numTracks
var BASE_H = 120;
var RADIUS = 32.8;        // Kreisradius bei 100 %
var SCALES = [0.75, 1, 1.5, 2];
var PULSE_ACCENT = 0.22;  // Puls auf der Eins (Anteil des Radius)
var PULSE_BEAT = 0.14;    // Puls auf den anderen Vierteln
var AUTO_OPEN = 1;        // 1 = Fenster beim Laden des Devices automatisch oeffnen (Standard), 0 = verborgen
var NUM_SIZE = 1 / 3;     // Schriftgroesse der Zaehlzahl im Kreis (Anteil des Kreisdurchmessers)
var REC_COLOR = [1.0, 0.16, 0.16];

var pieMode = 0;
var resDiv = 4;           // Schritte pro Bar: 4, 8, 16; 0 = kontinuierlich (Standard: 1/4 Bar)
var pulseOn = 1;
var countOn = 1;          // Mitzaehlen (1-2-3-4) in der Kreismitte
var lastQi = -1;
var titleOn = 1;          // Titelleiste standardmaessig sichtbar

var task = null;
var ready = false;
var pollCount = 0;

var song = null;
var barBeats = 4.0;
var songTime = 0;
var trackApis = [];
var state = [];
var warned = {};

var assumedOpen = false;  // Rueckfall, falls die Fensterabfrage nicht funktioniert
var lastCmd = "";
var wantSize = null;
var lastWinW = 0;
var lastWinH = 0;
var flagTask = null;
var reopenTask = null;
var openTask = null;
var layoutTask = null;
var FILE_NAME = "clip_pies_window.txt";
var UNSET = -10000;
var DEF_X = 60, DEF_Y = 120;                 // Standardposition (Fensterinhalt)
var posX = UNSET, posY = UNSET;              // gemerkte Position (Fensterinhalt, global aus Datei)
var factor = 1;                              // aktuelle Skalierung (1 = 100 %)
var layoutReady = false;                     // Fenster wurde nach dem Oeffnen platziert
var curX = 0, curY = 0;                      // zuletzt selbst gesetzte Position
var offX = 0, offY = 0;                      // Abweichung gesetzt <-> gemessen (Titelleiste)
var calibrate = false;
var skip = 0;                                // nach eigener Aenderung kurz nicht messen
var stable = 0, dragged = false;
var mW = 0, mH = 0, lastX = 0, lastY = 0;
var initTime = 0;

function freshState() {
    return {
        exists: false, trackId: "", name: "", color: [0.5, 0.5, 0.5],
        active: false, frac: 0,
        slot: -1, clip: null, cstart: 0, cend: 4, bars: 0,
        isMidi: 0, rec: false,
        recFixed: 0, recLen0: -1, recPos0: 0     // Aufnahme: 0 = unklar, 1 = feste Laenge, 2 = frei
    };
}

for (var n = 0; n < MAX_TRACKS; n++) {
    state.push(freshState());
    trackApis.push(null);
}

function warnOnce(key, e) {
    if (!warned[key]) {
        warned[key] = true;
        post("clip_pies: " + key + ": " + e + "\n");
    }
}

function num(x, fallback) {
    var v = (x instanceof Array) ? x[0] : x;
    v = Number(v);
    return isNaN(v) ? fallback : v;
}

function str(x) {
    if (x instanceof Array) return x.join(" ");
    return (x === undefined || x === null) ? "" : String(x);
}

function isValid(api) {
    return !!api && parseInt(api.id, 10) !== 0;
}

// Sicheres get: prueft das Objekt unmittelbar vor dem Zugriff (verhindert "get: no valid object set")
function gget(api, prop) {
    if (!isValid(api)) {
        var p = "";
        try { p = api ? api.path : "(null)"; } catch (e) {}
        warnOnce("get " + prop, "kein gueltiges Objekt (" + p + ")");
        return undefined;
    }
    return api.get(prop);
}

// ---------------------------------------------------------------- Start / Stop

function init() {
    stop();
    for (var i = 0; i < MAX_TRACKS; i++) {
        state[i] = freshState();
        trackApis[i] = null;
    }
    song = new LiveAPI("live_set");
    initTime = new Date().getTime();
    loadFile();
    post("clip_pies: Info: Fensterdatei " + (dataDir() ? dataDir() + FILE_NAME : "(kein Pfad)") +
         ", Position " + posX + "/" + posY + ", Skalierung " + Math.round(factor * 100) + " %\n");
    pollCount = 0;
    ready = true;
    task = new Task(poll, this);
    task.interval = pollInterval();
    task.repeat();
    mgraphics.redraw();

    if (AUTO_OPEN) {
        if (openTask) openTask.cancel();
        openTask = new Task(function () {
            sendWin("open");
            scheduleFlags(150);
            scheduleLayout(350);
        }, this);
        openTask.schedule(400);
    }
}

function bang() { init(); }

function stop() {
    if (task) { task.cancel(); task = null; }
    ready = false;
}

// ---------------------------------------------------------------- Einstellungen

function mode(v) { pieMode = v ? 1 : 0; mgraphics.redraw(); }
function msg_int(v) { mode(v); }

function resolution(v) {
    var opts = [4, 8, 16, 0];
    var i = Math.max(0, Math.min(3, Math.floor(Number(v)) || 0));
    resDiv = opts[i];
    mgraphics.redraw();
}

function pulse(v) { pulseOn = v ? 1 : 0; mgraphics.redraw(); }

function count(v) { countOn = v ? 1 : 0; mgraphics.redraw(); }

function winscale(v) {
    // Beim Laden schickt das live.tab seinen Standardwert; der darf die gespeicherte Skalierung nicht ueberschreiben.
    if (new Date().getTime() - initTime < 1500) return;
    var i = Math.max(0, Math.min(SCALES.length - 1, Math.floor(Number(v)) || 0));
    factor = clampF(SCALES[i]);
    applySize();
}

function clampF(z) {
    var zmax = Math.min(2.5, 3000 / BASE_W);
    return Math.max(0.3, Math.min(zmax, Math.round(z * 100) / 100));
}

function winW() { return Math.round(BASE_W * factor); }
function winH() { return Math.round(BASE_H * factor); }

// Groesse aus der Skalierung setzen (nur wenn das Fenster offen und platziert ist)
function applySize() {
    var wi = readWindow();
    if (wi && wi.vis && layoutReady) {
        wantSize = [winW(), winH()];
        syncWindow();
    }
}

// Abtastrate: mit vielen Tracks etwas seltener, damit die LiveAPI-Abfragen nicht ueberhandnehmen
function pollInterval() {
    return numTracks <= 8 ? 25 : (numTracks <= 16 ? 33 : 40);
}

// Anzahl Kuchendiagramme (1-24); das Fenster wird in der Breite angepasst (95 px pro Spalte)
function tracks(v) {
    var n = Math.floor(Number(v));
    if (isNaN(n)) n = 8;
    n = Math.max(1, Math.min(MAX_TRACKS, n));
    numTracks = n;
    BASE_W = CELL_W * n;
    pollCount = 0;                           // Trackliste beim naechsten Poll neu einlesen
    if (task) task.interval = pollInterval();
    factor = clampF(factor);
    applySize();                             // Seitenverhaeltnis bleibt fest
    mgraphics.redraw();
}

// ---------------------------------------------------------------- Fenster

function readWindow() {
    // liefert {vis, w, h}; vis = false, wenn kein Fenster offen ist; null bei Fehler
    try {
        var wd = this.patcher.wind;
        if (!wd) return { vis: false, w: 0, h: 0, loc: null };
        var sz = wd.size;
        var loc = null;
        try {                                   // nur lesen (wie RandomLiveSet), nie setzen
            var lc = wd.location;
            if (lc && lc.length >= 2 && isFinite(lc[0]) && isFinite(lc[1]) &&
                Math.abs(lc[0]) < 20000 && Math.abs(lc[1]) < 20000) loc = [Number(lc[0]), Number(lc[1])];
        } catch (e0) { warnOnce("location", e0); }
        return { vis: !!wd.visible, w: Number(sz[0]), h: Number(sz[1]), loc: loc };
    } catch (e) {
        warnOnce("window", e);
        return null;
    }
}

function isWindowOpen() {
    var wi = readWindow();
    var vis = wi ? wi.vis : assumedOpen;
    // Wenn zuletzt "close" gesendet wurde, die Anzeige aber noch "sichtbar" meldet,
    // gilt das Fenster als geschlossen (damit der naechste Klick wieder oeffnet).
    if (vis && lastCmd === "close") vis = false;
    return vis;
}

function sendWin(cmd) {
    lastCmd = cmd;
    if (cmd === "close") layoutReady = false;
    assumedOpen = (cmd === "open");
    outlet(1, cmd);
}

function applyFlags() {
    outlet(0, "window", "flags", "close");     // roter Punkt funktioniert
    outlet(0, "window", "flags", "grow");      // Groesse frei ziehbar
    outlet(0, "window", "flags", "float");     // bleibt im Vordergrund
    outlet(0, "window", "flags", titleOn ? "title" : "notitle");
    outlet(0, "window", "exec");
}

function scheduleFlags(ms) {
    if (flagTask) flagTask.cancel();
    flagTask = new Task(applyFlags, this);
    flagTask.schedule(ms || 150);
}

function togglewin() {
    if (isWindowOpen()) {
        sendWin("close");
    } else {
        sendWin("open");
        scheduleFlags(150);
        scheduleLayout(350);
    }
}

function toggletitle() {
    titleOn = titleOn ? 0 : 1;
    var open = isWindowOpen();
    applyFlags();
    if (open) {
        // Titelleiste aendert sich zuverlaessig nur, wenn das Fenster neu geoeffnet wird
        sendWin("close");
        if (reopenTask) reopenTask.cancel();
        reopenTask = new Task(function () {
            sendWin("open");
            scheduleFlags(200);
            scheduleLayout(400);
        }, this);
        reopenTask.schedule(150);
    }
}

function fitBox(w, h) {
    try {
        box.rect = [0, 0, w, h];
        var r = box.rect;
        if (Math.round(r[2] - r[0]) !== Math.round(w) || Math.round(r[3] - r[1]) !== Math.round(h)) {
            box.setattr("presentation_rect", [0, 0, w, h]);
        }
    } catch (e) {
        warnOnce("fitBox", e);
    }
}

// ---- Position / Skalierung (Verfahren wie RandomLiveSet) ----

function dataDir() {
    try {
        var p = this.patcher;
        var path = "";
        while (p) {
            path = p.filepath;
            if (path) break;
            p = p.parentpatcher;
        }
        if (!path) return "";
        var i = Math.max(path.lastIndexOf("/"), path.lastIndexOf("\\"));
        return i >= 0 ? path.substring(0, i + 1) : "";
    } catch (e) {
        warnOnce("dataDir", e);
        return "";
    }
}

function loadFile() {
    var dir = dataDir();
    if (!dir) return;
    var f = null;
    try {
        f = new File(dir + FILE_NAME, "read");
        if (f.isopen) {
            var line = f.readline();
            var a = String(line).split(" ");
            var x = Number(a[0]), y = Number(a[1]), pc = Number(a[2]);
            if (isFinite(x) && isFinite(y) && x > -5000 && x < 8000 && y > -2000 && y < 5000) {
                posX = Math.round(x);
                posY = Math.round(y);
            }
            if (isFinite(pc) && pc >= 30 && pc <= 250) factor = clampF(pc / 100);
        }
    } catch (e) {
        warnOnce("loadFile", e);
    }
    if (f) { try { f.close(); } catch (e2) {} }
}

function saveFile() {
    var px = posX > -5000 ? posX : curX, py = posY > -2000 ? posY : curY;
    if (!(px > -5000 && py > -2000)) return;
    var dir = dataDir();
    if (!dir) { warnOnce("saveFile", "kein Pfad zum Device gefunden, Position wird nicht gespeichert"); return; }
    var f = null;
    try {
        f = new File(dir + FILE_NAME, "write", "TEXT");
        if (f.isopen) f.writeline(px + " " + py + " " + Math.round(factor * 100));
        else warnOnce("saveFile", "Datei nicht beschreibbar: " + dir + FILE_NAME);
    } catch (e) {
        warnOnce("saveFile", e);
    }
    if (f) { try { f.close(); } catch (e2) {} }
}

function scheduleLayout(ms) {
    layoutReady = false;
    if (layoutTask) layoutTask.cancel();
    layoutTask = new Task(placeWindow, this);
    layoutTask.schedule(ms || 350);
}

// Fenster auf gemerkte Position und Groesse setzen (window size l t r b)
function placeWindow() {
    var w = winW(), h = winH();
    var left = (posX > -5000 && posX < 8000) ? posX : DEF_X;
    var top = (posY > -2000 && posY < 5000) ? posY : DEF_Y;
    curX = left;
    curY = top;
    calibrate = true;
    skip = 3;
    stable = 0;
    dragged = false;
    wantSize = null;
    lastWinW = 0;
    lastWinH = 0;
    layoutReady = true;
    outlet(0, "window", "size", left, top, left + w, top + h);
    outlet(0, "window", "exec");
}

// Fensterposition zuruecksetzen (falls das Fenster ausserhalb des Bildschirms liegt)
function resetpos() {
    posX = DEF_X + 40;
    posY = DEF_Y;
    var wi = readWindow();
    if (wi && wi.vis && layoutReady) placeWindow();
    saveFile();
}

// Passt die jsui an die Fenstergroesse an, haelt das Seitenverhaeltnis und merkt Position/Skalierung.
function syncWindow() {
    var wi = readWindow();
    if (!wi || !wi.vis) return false;
    if (wantSize) {
        try { this.patcher.wind.size = [wantSize[0], wantSize[1]]; } catch (e) { warnOnce("size", e); }
        wantSize = null;
        skip = 2;
        stable = 0;
        dragged = false;
        mW = 0;
        saveFile();
        return false;                       // naechste Runde liest die neue Groesse
    }
    var fit = false;
    if (wi.w > 40 && wi.h > 40 && (wi.w !== lastWinW || wi.h !== lastWinH)) {
        lastWinW = wi.w;
        lastWinH = wi.h;
        fitBox(wi.w, wi.h);
        fit = true;
    }
    if (!layoutReady) return fit;
    if (skip > 0) { skip--; return fit; }
    if (calibrate) {                        // einmal messen, wo Live das Fenster wirklich hinstellt
        calibrate = false;
        if (wi.loc) {
            offX = wi.loc[0] - curX;
            offY = wi.loc[1] - curY;
            lastX = wi.loc[0];
            lastY = wi.loc[1];
        }
        mW = wi.w;
        mH = wi.h;
        return fit;
    }
    if (!wi.loc) return fit;
    if (wi.w !== mW || wi.h !== mH || wi.loc[0] !== lastX || wi.loc[1] !== lastY) {
        mW = wi.w;
        mH = wi.h;
        lastX = wi.loc[0];
        lastY = wi.loc[1];
        stable = 0;
        dragged = true;
        return fit;
    }
    if (!dragged || ++stable < 3) return fit;
    dragged = false;
    var zw = wi.w / BASE_W, zh = wi.h / BASE_H;
    factor = clampF(Math.abs(zw - factor) >= Math.abs(zh - factor) ? zw : zh);
    var w = winW(), h = winH();
    if (w !== wi.w || h !== wi.h) {         // auf festes Seitenverhaeltnis bringen
        try { this.patcher.wind.size = [w, h]; } catch (e2) { warnOnce("size", e2); }
        mW = w;
        mH = h;
        skip = 2;
    }
    posX = curX = lastX - offX;
    posY = curY = lastY - offY;
    saveFile();
    return fit;
}

// ---------------------------------------------------------------- Polling

function poll() {
    if (!ready) return;
    var meta = (pollCount % META_EVERY === 0);
    var doWin = (pollCount % WIN_EVERY === 0);
    pollCount++;

    if (!isValid(song)) {
        if (meta) song = new LiveAPI("live_set");    // nur alle ~0.5 s erneut versuchen
        if (!isValid(song)) return;
    }

    var changed = false;

    if (meta) {
        try {
            var numr = num(gget(song, "signature_numerator"), 4);
            var den = num(gget(song, "signature_denominator"), 4);
            barBeats = numr * 4.0 / den;
            if (syncTracks()) changed = true;
        } catch (e) { warnOnce("meta", e); }
    }

    try { songTime = num(gget(song, "current_song_time"), songTime); } catch (e1) { warnOnce("songtime", e1); }

    var anyActive = false;
    for (var i = 0; i < numTracks; i++) {
        try {
            if (updateTrack(i, meta)) changed = true;
        } catch (e2) {
            warnOnce("track " + (i + 1), e2);
        }
        if (state[i].active) anyActive = true;
    }

    if (doWin) {
        try { if (syncWindow()) changed = true; } catch (e3) { warnOnce("syncWindow", e3); }
    }

    if (pulseOn && anyActive) changed = true;       // Puls braucht laufende Neuzeichnung
    var qiNow = quarterInfo().qi;
    if (qiNow !== lastQi) {                         // neues Viertel -> Zaehlzahl wechselt
        lastQi = qiNow;
        if (countOn && anyActive) changed = true;
    }

    if (changed) mgraphics.redraw();
}

// Trackliste ueber die ID-Liste von live_set lesen: so werden nie Pfade zu fehlenden Tracks angelegt.
function syncTracks() {
    var changed = false;
    var tl = gget(song, "tracks");                    // ["id", 12, "id", 13, ...]
    var count = (tl instanceof Array) ? Math.floor(tl.length / 2) : 0;

    for (var i = 0; i < numTracks; i++) {
        var s = state[i];

        if (i >= count) {
            if (s.exists) changed = true;
            state[i] = freshState();
            trackApis[i] = null;
            continue;
        }

        var tid = String(tl[2 * i + 1]);
        if (tid !== s.trackId || !trackApis[i]) {
            trackApis[i] = new LiveAPI("id " + tid);
            s.trackId = tid;
            s.clip = null;
            s.slot = -1;
            changed = true;
        }

        var t = trackApis[i];
        if (!isValid(t)) {
            if (s.exists) changed = true;
            s.exists = false;
            continue;
        }

        var nm = str(gget(t, "name"));
        var c = num(gget(t, "color"), 0x888888);
        var col = [((c >> 16) & 255) / 255, ((c >> 8) & 255) / 255, (c & 255) / 255];
        if (!s.exists || nm !== s.name ||
            col[0] !== s.color[0] || col[1] !== s.color[1] || col[2] !== s.color[2]) {
            changed = true;
        }
        s.exists = true;
        s.name = nm;
        s.color = col;
    }
    return changed;
}

function readClipMeta(s) {
    if (!isValid(s.clip)) return;
    var looping = num(gget(s.clip, "looping"), 1);
    if (looping) {
        s.cstart = num(gget(s.clip, "loop_start"), 0);
        s.cend = num(gget(s.clip, "loop_end"), barBeats);
    } else {
        s.cstart = num(gget(s.clip, "start_marker"), 0);
        s.cend = num(gget(s.clip, "end_marker"), barBeats);
    }
}

// Anteil des Clips, der noch uebrig ist (1 = Vollkreis, schrumpft bis ~0)
function remaining(rel, len) {
    var elapsed;
    if (resDiv > 0) {
        var step = barBeats / resDiv;
        var k = Math.floor(rel / step + 1e-6);
        if (pieMode === 0) {
            var total = Math.max(1, Math.round(len / step));
            elapsed = Math.min(k, total - 1) / total;
        } else {
            elapsed = (k % resDiv) / resDiv;
        }
    } else if (pieMode === 0) {
        elapsed = Math.min(0.9999, rel / len);
    } else {
        var relBar = rel - Math.floor(rel / barBeats) * barBeats;
        elapsed = relBar / barBeats;
    }
    return 1 - elapsed;
}

function updateTrack(i, meta) {
    var s = state[i];
    var t = trackApis[i];
    var active = false;
    var frac = 0;
    var prevRec = s.rec;
    s.rec = false;

    if (s.exists && isValid(t)) {
        var slot = num(gget(t, "playing_slot_index"), -1);
        if (slot >= 0) {
            if (slot !== s.slot || !s.clip) {
                s.clip = new LiveAPI("live_set tracks " + i + " clip_slots " + slot + " clip");
                s.slot = slot;
                s.recFixed = 0;
                s.recLen0 = -1;
                readClipMeta(s);
                s.isMidi = isValid(s.clip) ? num(gget(s.clip, "is_midi_clip"), 0) : 0;
            }

            if (isValid(s.clip)) {
                var isRec = num(gget(s.clip, "is_recording"), 0) > 0;
                var isOvr = s.isMidi ? (num(gget(s.clip, "is_overdubbing"), 0) > 0) : false;
                if (isRec || meta) readClipMeta(s);      // waehrend der Aufnahme jeden Poll
                var pos = num(gget(s.clip, "playing_position"), 0);
                var rel = pos - s.cstart;
                if (rel < 0) rel = 0;
                var len = Math.max(0.001, s.cend - s.cstart);

                // Aufnahme-Typ erkennen: feste Laenge / Overdub (Laenge bleibt konstant)
                // oder freie Aufnahme (Laenge waechst mit dem Playhead).
                var freeRec = false;
                if (isRec) {
                    if (s.recLen0 < 0) { s.recLen0 = len; s.recPos0 = rel; }
                    if (s.recFixed === 0) {
                        if (len > s.recLen0 + 0.01) s.recFixed = 2;
                        else if (rel - s.recPos0 > 0.5 && len > rel + 0.01) s.recFixed = 1;
                    }
                    if (s.recFixed === 2) freeRec = true;
                    else if (s.recFixed === 0 && !(len > rel + 0.01)) freeRec = true;
                } else {
                    s.recFixed = 0;
                    s.recLen0 = -1;
                }

                if (freeRec) {
                    frac = 1;                            // Laenge unbekannt -> Vollkreis
                    s.bars = -1;
                } else {
                    frac = remaining(rel, len);
                    s.bars = len / barBeats;
                }
                s.rec = isRec || isOvr;                  // Aufnahme / Overdub -> rot
                active = true;
            } else {
                s.clip = null;
                s.slot = -1;
            }
        } else {
            s.slot = -1;
            s.clip = null;
            s.recFixed = 0;
            s.recLen0 = -1;
        }
    } else if (s.exists) {
        s.exists = false;                    // Track verschwunden; syncTracks raeumt beim naechsten Meta-Takt auf
    }

    var changed = (active !== s.active) || (Math.abs(frac - s.frac) > 1e-4) || (prevRec !== s.rec);
    s.active = active;
    s.frac = frac;
    return changed;
}

// ---------------------------------------------------------------- Zeichnen

function drawPie(cx, cy, r, frac) {
    if (frac >= 0.9999) {
        mgraphics.ellipse(cx - r, cy - r, 2 * r, 2 * r);
        mgraphics.fill();
        return;
    }
    // frac = verbleibender Anteil; der abgelaufene Teil wird ab 12 Uhr im Uhrzeigersinn "weggefressen"
    var a0 = -Math.PI / 2 + (1 - frac) * 2 * Math.PI;
    var steps = Math.max(2, Math.ceil(frac * 96));
    mgraphics.move_to(cx, cy);
    for (var j = 0; j <= steps; j++) {
        var a = a0 + frac * 2 * Math.PI * j / steps;
        mgraphics.line_to(cx + r * Math.cos(a), cy + r * Math.sin(a));
    }
    mgraphics.close_path();
    mgraphics.fill();
}

function fitText(txt, maxW) {
    if (!txt) return "";
    var m = mgraphics.text_measure(txt);
    if (m[0] <= maxW) return txt;
    var t = txt;
    while (t.length > 1) {
        t = t.substring(0, t.length - 1);
        if (mgraphics.text_measure(t + "…")[0] <= maxW) return t + "…";
    }
    return t;
}

function barsText(b) {
    if (b < 0) return "rec";
    if (!(b > 0)) return "";
    return (Math.round(b * 100) / 100) + " bar";
}

// Position in der Songzeit: qi = Viertel im Bar (0-3), ph = Phase im Viertel (0..1)
function quarterInfo() {
    var q = barBeats / 4.0;
    if (!(q > 0)) return { qi: 0, ph: 0 };
    var u = songTime / q;
    var fl = Math.floor(u + 1e-6);
    var ph = u - fl;
    if (ph < 0) ph = 0;
    return { qi: ((fl % 4) + 4) % 4, ph: ph };
}

// Radius-Faktor des Metronom-Pulses: Anschlag auf jedem 1/4 Bar, zerfaellt bis zum naechsten
function pulseFactor() {
    if (!pulseOn) return 1;
    var qn = quarterInfo();
    var e = Math.pow(1 - qn.ph, 2);
    return 1 + (qn.qi === 0 ? PULSE_ACCENT : PULSE_BEAT) * e;
}

function paint() {
    var w = box.rect[2] - box.rect[0];
    var h = box.rect[3] - box.rect[1];
    var sc = Math.min(w / BASE_W, h / BASE_H);
    if (!(sc > 0)) return;

    mgraphics.set_source_rgba(0.29, 0.29, 0.29, 1);      // Dunkelgrau wie Ableton (#4a4a4a)
    mgraphics.rectangle(0, 0, w, h);
    mgraphics.fill();

    // dunkle Trennlinien zwischen den Track-Spalten (volle Fensterhoehe)
    mgraphics.set_source_rgba(0.17, 0.17, 0.17, 1);       // #2b2b2b
    mgraphics.set_line_width(1);
    for (var q = 1; q < numTracks; q++) {
        var lx = Math.round(w / numTracks * q) + 0.5;
        mgraphics.move_to(lx, 0);
        mgraphics.line_to(lx, h);
        mgraphics.stroke();
    }

    var labelH = 24 * sc;     // Platz fuer Trackname (oben) bzw. Bar-Anzahl (unten)
    var cellW = w / numTracks;
    var areaH = h - 2 * labelH;
    // Maximaler Radius beim Puls: darf bis kurz vor die Beschriftung wachsen, nicht in die Nachbarspalte
    var rMax = Math.min(cellW / 2 - 2 * sc, h / 2 - 20 * sc);
    var rBase = Math.min(RADIUS * sc, rMax / 1.05);
    if (rBase < 2) return;
    var pm = Math.min(pulseFactor(), rMax / rBase);
    var qNow = quarterInfo().qi;

    mgraphics.select_font_face("Arial");
    mgraphics.set_font_size(Math.max(7, 11 * sc));

    for (var i = 0; i < numTracks; i++) {
        var s = state[i];
        var cx = cellW * (i + 0.5);
        var cy = h / 2;
        var col = s.rec ? REC_COLOR : s.color;             // Aufnahme/Overdub: rot
        var r = s.active ? rBase * pm : rBase;

        // Hintergrundkreis
        mgraphics.set_source_rgba(col[0], col[1], col[2], s.active ? 0.22 : 0.16);
        mgraphics.ellipse(cx - r, cy - r, 2 * r, 2 * r);
        mgraphics.fill();

        // Kuchenstueck
        if (s.active && s.frac > 0) {
            mgraphics.set_source_rgba(col[0], col[1], col[2], 1);
            drawPie(cx, cy, r, s.frac);
        }

        // Umrandung (bei Aufnahme dicker)
        mgraphics.set_source_rgba(col[0], col[1], col[2], s.active ? 0.9 : 0.35);
        mgraphics.set_line_width((s.rec ? 4 : 1.5) * sc);
        mgraphics.ellipse(cx - r, cy - r, 2 * r, 2 * r);
        mgraphics.stroke();

        // Zaehlzahl in der Kreismitte: Viertel im Bar 1-2-3-4 (weiss, ca. 1/3 des Kreisdurchmessers)
        if (countOn && s.active) {
            var ns = 2 * rBase * NUM_SIZE;
            var nt = "" + (qNow + 1);
            mgraphics.set_font_size(ns);
            var nw = mgraphics.text_measure(nt)[0];
            var ny = cy + ns * 0.36;
            mgraphics.set_source_rgba(0, 0, 0, 0.45);          // dezenter Schatten fuer Lesbarkeit
            mgraphics.move_to(cx - nw / 2 + sc, ny + sc);
            mgraphics.show_text(nt);
            mgraphics.set_source_rgba(1, 1, 1, 1);
            mgraphics.move_to(cx - nw / 2, ny);
            mgraphics.show_text(nt);
            mgraphics.set_font_size(Math.max(7, 11 * sc));
        }

        // Trackname (oben)
        var label = s.exists ? fitText(s.name, cellW - 8 * sc) : "";
        if (label) {
            var tw = mgraphics.text_measure(label)[0];
            mgraphics.set_source_rgba(1, 1, 1, s.active ? 0.9 : 0.5);
            mgraphics.move_to(cx - tw / 2, labelH - 8 * sc);
            mgraphics.show_text(label);
        }

        // Clip-Laenge in Bars (unten), nur solange ein Clip laeuft
        if (s.active) {
            var bt = barsText(s.bars);
            var bw = mgraphics.text_measure(bt)[0];
            if (s.rec) mgraphics.set_source_rgba(1, 0.4, 0.4, 1);
            else mgraphics.set_source_rgba(1, 1, 1, 0.6);
            mgraphics.move_to(cx - bw / 2, h - 8 * sc);
            mgraphics.show_text(bt);
        }
    }
}

function onresize() { mgraphics.redraw(); }
