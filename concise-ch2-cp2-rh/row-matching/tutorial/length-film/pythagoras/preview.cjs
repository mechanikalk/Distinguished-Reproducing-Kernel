const path=require('node:path'),fs=require('node:fs'),os=require('node:os');
const {createCanvas}=require(require.resolve('@napi-rs/canvas',{paths:[process.cwd(),path.join(os.homedir(),'.cache/codex-runtimes/codex-primary-runtime/dependencies/node')]}));
const draw=new Function(require('./compose.cjs')()+'\nreturn draw')();
const list=JSON.parse(fs.readFileSync('../timeline.json')).slice(0,8).concat(JSON.parse(fs.readFileSync("spoken.json")));
if(fs.existsSync('.build/beats.json'))for (const b of JSON.parse(fs.readFileSync('.build/beats.json')))list[b.id]=b;
const slots=process.argv.slice(2).map(Number);
if(slots.length===0)for(let i=0;i<list.length;i++)slots.push(i);
const scene=createCanvas(1280,720),c=scene.getContext('2d'),samples=[.15,.44,.72,.933];
const out=createCanvas(1600,225*slots.length),ctx=out.getContext('2d');
for(const [i,k] of slots.entries()){
 const b=list[k];for(let j=0;j<samples.length;j++){
 draw(c,b,b.duration*samples[j],k);ctx.drawImage(scene,400*j,i*225,400,225);
 if(j===3)fs.writeFileSync('.build/scene'+k+'.png',scene.toBuffer('image/png'));
 }}
fs.writeFileSync('.build/check.jpg',out.toBuffer('image/jpeg',91));
