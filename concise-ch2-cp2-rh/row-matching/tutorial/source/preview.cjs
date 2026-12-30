const fs=require('fs'),{createCanvas}=require('@napi-rs/canvas');
const src=fs.readFileSync('source/engine.js','utf8');
const run=new Function(src+(src.trim().endsWith('// end')?'':'\n c.restore();}')+';return draw')();
const beats=JSON.parse(fs.readFileSync('.build/beats.json'));
const start=Number(process.argv[2]||1),end=Number(process.argv[3]||9),fraction=Number(process.argv[4]||1);
const bs=beats.filter(b=>b.scene>=start&&b.scene<=end),cols=3,w=432,h=243;
const sheet=createCanvas(w*cols,(h+18)*Math.ceil(bs.length/cols)),out=sheet.getContext('2d');
bs.forEach((b,i)=>{
 let frame=createCanvas(1280,720),ctx=frame.getContext('2d')
 run(ctx,b,b.spokenDuration*fraction,beats.indexOf(b))
 const x=w*(i%cols),y=(h+18)*Math.floor(i/cols);
 out.drawImage(frame,x,y,w,h);out.fillStyle='#404858';out.fillRect(x,y+h,w,18);out.fillStyle='#fff';out.font='13px Arial';out.fillText(b.id,x+10,y+h+14)
});
fs.writeFileSync('.build/check'+start+'.jpg',sheet.toBuffer('image/jpeg',93));
