import fs from 'node:fs/promises';
import path from 'node:path';
import crypto from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {PresentationFile,FileBlob} from '@oai/artifact-tool';
import {finalizePresentation} from '/Users/socrates/.codex/plugins/cache/openai-primary-runtime/presentations/26.1007.11041/skills/presentations/container_tools/artifact_tool_utils.mjs';

const ROOT='/Users/socrates/projects/physics/fpl/v2';
const BUILD=path.join(ROOT,'tmp/compact-dual-presentation/metric-update');
const SOURCE=path.join(ROOT,'output/compact-dual-presentation/compact-dual-geometry-slides.pptx');
const FINAL=path.join(ROOT,'output/compact-dual-presentation/compact-dual-geometry-corrected.pptx');
const SKILL='/Users/socrates/.codex/plugins/cache/openai-primary-runtime/presentations/26.1007.11041/skills/presentations';
const PY='/Users/socrates/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/bin/python3';
await fs.mkdir(path.join(BUILD,'renders'),{recursive:true});
const deck=await PresentationFile.importPptx(await FileBlob.load(SOURCE));
if(deck.slides.items.length!==30)throw new Error('Unexpected source slide count');
function shape(slide,name){
 const result=slide.shapes.items.find(s=>s.name===name);
 if(!result)throw new Error(`Missing ${name}`);
 return result;
}
function change(slide,name,value,position,size){
 const s=shape(slide,name);s.text=value;
 if(position)s.position=position;
 if(size)s.text.style={...s.text.style,fontSize:size};
 return s;
}
const s5=deck.slides.items[4],s7=deck.slides.items[6];
change(s5,'text-32','dsᴷ² = ∑ hᵢⱼ̄ dzᵢ d z̄ⱼ');
change(s5,'text-33','Curvature normalization: ds² = (4/3) dsᴷ²');
s5.speakerNotes.text='The original kernel metric is h_{i bar j}=g^K_{i bar j}=partial_i partial_barj log K. Differentiation gives h_{i bar j}=3(delta_ij/B-epsilon conjugate(z_i)z_j/B^2), where B=1+epsilon |z|^2. Its line element is ds_K^2=sum h_{i bar j} dz_i dbar z_j. Only after this derivation do we introduce the common-origin manuscript normalization ds^2=(4/3)ds_K^2, which sets holomorphic sectional curvature to epsilon. At the origin the original real metric is 3 I4 and the scaled metric is 4 I4. Superscript K identifies the kernel metric. The next slides retain this distinction.\n\nSources\n/Users/socrates/projects/physics/fpl/papers/ch2-cp2-common-origin/tex/compact-dual.tex\n/Users/socrates/projects/physics/fpl/papers/ch2-cp2-common-origin/tex/quantum-kernel.tex';
change(s7,'text-45','The original 4 × 4 kernel metric');
change(s7,'text-47','a = |z₁|²        b = |z₂|²        c + id = z̄₁ z₂',
 {left:74,top:153,width:1132,height:58},32);
change(s7,'text-48','Gᴷε = 3/B²',
 {left:74,top:346,width:240,height:66},36);
const B=s7.shapes.add({geometry:'textbox',name:'kernel-metric-denominator',
 position:{left:74,top:218,width:1132,height:54},fill:'none',line:{fill:'none',width:0}});
B.text='B = 1 + εa + εb';
B.text.style={fontSize:32,typeface:'STIX Two Text',color:'#152A3B',alignment:'left',verticalAlignment:'middle',insets:0,autoFit:'none',wrap:'none'};
const rows=[['1 + εb','0','−εc','−εd'],['0','1 + εb','εd','−εc'],
 ['−εc','εd','1 + εa','0'],['−εd','−εc','0','1 + εa']];
for(let r=0;r<4;r++)for(let c=0;c<4;c++)
 change(s7,`text-${51+r*4+c}`,rows[r][c],
  {left:385+c*180,top:281+r*58,width:180,height:58},36);
change(s7,'text-49','(',{left:307,top:223,width:80,height:296},260);
change(s7,'text-50',')',{left:1103,top:223,width:80,height:296},260);
change(s7,'text-67','Curvature normalization: Gε = (4/3) Gᴷε',
 {left:74,top:540,width:1132,height:65},30);
change(s7,'text-68','zⱼ = xⱼ + iyⱼ       Coordinate order: (x₁, y₁, x₂, y₂)',
 {left:74,top:606,width:1132,height:51},26);
s7.speakerNotes.text='This is the explicit original real kernel metric, before the manuscript curvature rescaling. Retain the original coordinate definitions a=|z1|^2, b=|z2|^2, c=Re(conjugate(z1)z2), d=Im(conjugate(z1)z2), and B=1+epsilon(a+b). In the coordinate order (x1,y1,x2,y2), its matrix is (3/B^2) times the displayed real matrix. The Hermitian entries are h11=3(1+epsilon b)/B^2, h22=3(1+epsilon a)/B^2, h12=-3epsilon(c+i d)/B^2. Thus the mixed signs follow by expanding sum h_{i bar j} dz_i dbar z_j. The lower equation introduces the separate common-origin curvature normalization G_epsilon=(4/3)G^K_epsilon. It changes the common prefactor from 3/B^2 to 4/B^2 and does not change coordinates. All following distance and curvature slides use this scaled G_epsilon. The letters a and b always retain the original coordinate meanings on this slide.\n\nSources\nOriginal kernel metric in this conversation\n/Users/socrates/projects/physics/fpl/papers/ch2-cp2-common-origin/tex/compact-dual.tex';
const candidate=path.join(BUILD,'candidate.pptx');
await(await PresentationFile.exportPptx(deck)).save(candidate);
const preserved=path.join(BUILD,'candidate-preserved.pptx');
console.log(execFileSync(PY,[path.join(ROOT,'tmp/compact-dual-presentation/preserve-metric-parts.py'),SOURCE,candidate,preserved],{encoding:'utf8'}));
const sha=crypto.createHash('sha256').update(await fs.readFile(SOURCE)).digest('hex');
const result=await finalizePresentation({workspaceDir:ROOT,candidatePath:preserved,finalPath:FINAL,
 pythonExecutable:PY,
 integrityValidatorPath:path.join(SKILL,'container_tools/inspect_presentation_package_integrity.py'),
 layoutValidatorPath:path.join(SKILL,'container_tools/inspect_presentation_layout_geometry.py'),
 layoutArgs:['--expected-slide-size-emu','12192000,6858000','--validate-bullet-geometry','--validate-heading-fit'],
 requiredNativeChartOwnerSlides:[10,15],
 fontPolicy:{basis:'reference',families:['Helvetica Neue','STIX Two Text','STIX Two Math'],referencePath:SOURCE,referenceSha256:sha},
 verifyArtifactToolImport:true,receiptPath:path.join(BUILD,'validation-corrected.json')});
console.log(JSON.stringify(result));
const final=await PresentationFile.importPptx(await FileBlob.load(FINAL));
for(let i=0;i<final.slides.items.length;i++){
 const png=await final.export({slide:final.slides.items[i],format:'png',scale:2});
 await fs.writeFile(path.join(BUILD,'renders',`slide-${String(i+1).padStart(2,'0')}.png`),new Uint8Array(await png.arrayBuffer()));
 console.log(`Rendered ${i+1}/30`);
}
