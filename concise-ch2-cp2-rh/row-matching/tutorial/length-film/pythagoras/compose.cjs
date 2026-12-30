const fs=require('node:fs');
module.exports=()=>{
  const prefix=fs.readFileSync('../engine.js','utf8').split('}else if(k===8||k===9)')[0];
  const chapters=['shortcut','perpendicular','addition','finale'].map(s=>fs.readFileSync(s+'.js','utf8'));
  return prefix+'}\n'+chapters.join('\n')+'\n c.restore();\n}';
}
