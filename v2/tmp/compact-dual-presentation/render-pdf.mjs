import fs from 'node:fs/promises';
import { PresentationFile, FileBlob } from '@oai/artifact-tool';
const dir='/Users/socrates/projects/physics/fpl/v2/tmp/compact-dual-presentation/pdf-renders';
await fs.mkdir(dir,{recursive:true});
const deck=await PresentationFile.importPptx(await FileBlob.load('/Users/socrates/projects/physics/fpl/v2/output/compact-dual-presentation/compact-dual-geometry-slides.pptx'));
for(let i=0;i<deck.slides.items.length;i++){
 const blob=await deck.export({slide:deck.slides.items[i],format:'png',scale:2});
 await fs.writeFile(`${dir}/slide-${String(i+1).padStart(2,'0')}.png`,new Uint8Array(await blob.arrayBuffer()));
}
console.log(`Rendered ${deck.slides.items.length} slides at double resolution`);
