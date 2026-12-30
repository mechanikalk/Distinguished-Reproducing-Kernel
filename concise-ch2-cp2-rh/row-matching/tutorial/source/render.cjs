'use strict';
// Run from the tutorial directory after timing.py. Each JPEG holds for the
// number of 24 fps frames in its manifest entry, including the last entry.
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { Worker, isMainThread, parentPort, workerData } = require('node:worker_threads');
const fps = 24, scale = 1.5, width = 1920, height = 1080;
const build = path.resolve('.build'), out = path.join(build, 'frames');

if (isMainThread) {
  const beats = JSON.parse(fs.readFileSync(path.join(build, 'beats.json'), 'utf8'));
  const engine = fs.readFileSync(path.join(__dirname, 'engine.js'), 'utf8');
  const canvasModule = require.resolve('@napi-rs/canvas', { paths: [
    process.cwd(), path.resolve(path.dirname(process.execPath), '..'),
    path.join(os.homedir(), '.cache/codex-runtimes/codex-primary-runtime/dependencies/node')
  ] });
  let total = 0;
  const jobs = beats.map((beat, index) => {
    if (!Number.isSafeInteger(beat.frames) || beat.frames < 1 ||
        Math.abs(beat.duration * fps - beat.frames) > 1e-5 ||
        Math.abs(beat.start * fps - total) > 1e-5) {
      throw new Error('Unexpected cue timing for ' + beat.id);
    }
    const first = total + 1;
    total += beat.frames;
    return { beat, index, first };
  });
  if (!total) throw new Error('No cues to render');
  fs.mkdirSync(out, { recursive: true });
  const start = performance.now();
  const seconds = () => (performance.now() - start) / 1000;
  const count = Math.min(jobs.length, Number(process.env.RENDER_WORKERS) ||
    Math.min(6, Math.max(1, os.availableParallelism() - 1)));
  if (!Number.isSafeInteger(count) || count < 1) throw new Error('Invalid worker count');
  console.log('Rendering ' + total + ' frames with ' + count + ' workers');
  const results = new Array(jobs.length);
  let next = 0, done = 0, completed = 0;

  function publish() {
    const manifest = [];
    for (const runs of results) {
      // A worker compares within one cue. Compare neighbouring cues too.
      const prev = manifest.at(-1);
      if (prev && fs.readFileSync(path.join(out, prev.file))
          .equals(fs.readFileSync(path.join(out, runs[0].file)))) {
        prev.frames += runs.shift().frames;
      }
      manifest.push(...runs);
    }
    if (manifest.reduce((sum, entry) => sum + entry.frames, 0) !== total) {
      throw new Error('Frame count mismatch');
    }
    const destination = path.join(out, 'manifest.json');
    fs.writeFileSync(destination + '.tmp', JSON.stringify(manifest));
    fs.renameSync(destination + '.tmp', destination);
    console.log(manifest.length + ' JPEG runs for ' + total + ' frames in ' +
      seconds().toFixed(1) + ' seconds (' + Math.round(total / seconds()) + ' fps)');
  }

  function dispatch(worker) {
    if (next < jobs.length) worker.postMessage(jobs[next++]);
    else worker.postMessage(null);
  }
  for (let i = 0; i < count; i++) {
    const worker = new Worker(__filename, { workerData: { engine, canvasModule } });
    worker.on('message', ({ index, runs }) => {
      results[index] = runs;
      completed += jobs[index].beat.frames;
      done++;
      if (done % 10 === 0) {
        console.log(done + '/' + jobs.length + ' cues, ' + completed + '/' +
          total + ' frames in ' + seconds().toFixed(1) + ' seconds');
      }
      dispatch(worker);
      if (done === jobs.length) publish();
    });
    worker.on('exit', code => {
      if (code !== 0) throw new Error('Renderer worker exited with status ' + code);
    });
    dispatch(worker);
  }
} else {
  const { createCanvas } = require(workerData.canvasModule);
  const draw = new Function(workerData.engine + '\n;return draw')();
  const canvas = createCanvas(width, height), c = canvas.getContext('2d');
  c.scale(scale, scale);
  // canvas.data() points to the live backing store. Copy changed pixels
  // before drawing the next frame so equality checks see the previous frame.
  const previousPixels = Buffer.allocUnsafe(width * height * 4);
  parentPort.on('message', job => {
    if (!job) { parentPort.close(); return; }
    const { beat, index, first } = job;
    const runs = [];
    let previousJPEG;
    for (let f = 0; f < beat.frames; f++) {
      draw(c, beat, f / fps, index);
      const pixels = canvas.data();
      if (f && pixels.equals(previousPixels)) {
        runs.at(-1).frames++;
        continue;
      }
      pixels.copy(previousPixels);
      const jpeg = canvas.toBuffer('image/jpeg', 95);
      if (previousJPEG && jpeg.equals(previousJPEG)) {
        runs.at(-1).frames++;
        continue;
      }
      const file = String(first + f).padStart(7, '0') + '.jpg';
      fs.writeFileSync(path.join(out, file), jpeg);
      runs.push({ file, frames: 1 });
      previousJPEG = jpeg;
    }
    parentPort.postMessage({ index, runs });
  });
}
