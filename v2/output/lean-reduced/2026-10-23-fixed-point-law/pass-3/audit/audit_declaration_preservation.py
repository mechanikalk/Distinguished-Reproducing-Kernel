from pathlib import Path
import re,json,hashlib,sys
import argparse
parser=argparse.ArgumentParser(description='Audit retained Lean declarations against their original source blocks.')
parser.add_argument('--source', type=Path, default=Path(__file__).resolve().parents[1]/'source')
parser.add_argument('--original-root', type=Path, default=Path('/Users/socrates/projects/physics/fpl/v2'))
args=parser.parse_args()
copyroot=args.source.resolve()
originalroot=args.original_root.resolve()
audit=Path(__file__).resolve().parent
req=set(json.loads((audit/'required-names-pass3.json').read_text()))
records=json.loads((audit/'constant-dependencies-pass1-full.json').read_text())

def strip_comments(s):
    # Keep line numbers and string contents; erase only Lean comments.
    out=[]; i=0; depth=0; in_string=False
    while i<len(s):
        if depth:
            if s[i:i+2]=='/-':depth+=1;out.extend('  ');i+=2
            elif s[i:i+2]=='-/':depth-=1;out.extend('  ');i+=2
            else:out.append('\n' if s[i]=='\n' else ' ');i+=1
        elif in_string:
            out.append(s[i])
            if s[i]=='\\' and i+1<len(s):out.append(s[i+1]);i+=2
            elif s[i]=='"':in_string=False;i+=1
            else:i+=1
        elif s[i:i+2]=='/-':depth=1;out.extend('  ');i+=2
        elif s[i:i+2]=='--':
            j=s.find('\n',i);j=len(s) if j<0 else j
            out.extend(' '*(j-i));i=j
        else:
            if s[i]=='"':in_string=True
            out.append(s[i]);i+=1
    if depth:raise ValueError('Unterminated Lean block comment')
    return ''.join(out)

ATTR=r'(?:@\[[^\n]*\]\s*)?'
MOD=r'(?:(?:private|noncomputable|local|protected|unsafe|partial)\s+)*'
DK=r'(?:def|abbrev|theorem|lemma|structure|class|inductive|instance|opaque)'
DECL=re.compile(r'^'+ATTR+MOD+r'(?P<kind>'+DK+r')\s*(?P<rest>[^\n]*)')
BOUND=re.compile(r'(?m)^(?:'+ATTR+MOD+DK+r'\b|namespace\b|section\b|end\b|variable\b|variables\b|universe\b|universes\b|open\b|set_option\b|include\b|omit\b|attribute\b|import\b|local notation\b|notation\b|local infix\b|infix\b|syntax\b|macro\b|elab\b|run_cmd\b|#(?:check|print|eval)\b)')

def parse(s):
    raw=strip_comments(s); starts=list(BOUND.finditer(raw)); result=[]; stack=[]
    for ix,m in enumerate(starts):
        end=starts[ix+1].start() if ix+1<len(starts) else len(raw)
        text=raw[m.start():end];line=raw.count('\n',0,m.start())+1
        head=text.strip().splitlines()[0] if text.strip() else ''
        if head.startswith('namespace '):
            name=head[len('namespace '):].split()[0]
            stack.append(('namespace',name));continue
        if head=='section' or head.startswith('section '):stack.append(('section',''));continue
        if head=='end' or head.startswith('end '):
            if stack:stack.pop()
            continue
        d=DECL.match(text)
        if not d:continue
        rest=d.group('rest');kind=d.group('kind');nm=None
        if kind!='instance' or (rest and rest[0] not in ':({['):
            cand=re.match(r'([^\s(:{\[]+)',rest)
            if cand:nm=cand.group(1)
        ns='.'.join(v for k,v in stack if k=='namespace')
        q=(ns+'.'+nm) if nm else None
        normalized=' '.join(text.split())
        result.append({'kind':kind,'name':nm,'qualified_name':q,'line':line,'end_line':raw.count('\n',0,end)+1,
                       'normalized':normalized})
    return result

allmods=[];mismatches=[];unrequired=[];total=0;anon=0;structs=0
for p in sorted((copyroot/'Drk').rglob('*.lean')):
    rel=p.relative_to(copyroot);o=originalroot/rel
    ctext=p.read_text();otext=o.read_text();cur=parse(ctext);old=parse(otext);module=str(rel.with_suffix('')).replace('/','.')
    entries=[]
    for d in cur:
        matches=[x for x in old if x['normalized']==d['normalized']]
        q=d['qualified_name']
        kernel_names=[x for x in req if q and (x==q or x.endswith('.'+q) or x.startswith(q+'.'))]
        # Anonymous instances do not have source names; use matched original
        # source ranges to find the compiled generated declaration names.
        matched_ranges=[(x['line'],x['end_line']) for x in matches]
        if q is None:
            for r in records:
                ran=r.get('range')
                if r['module']==module and r['name'] in req and ran and any(a<=ran['start']<b for a,b in matched_ranges):kernel_names.append(r['name'])
        e={k:v for k,v in d.items() if k!='normalized'}
        e['preservation']='exact_after_comment_and_whitespace_normalization' if matches else 'mismatch_requires_review'
        e['original_matches']=[{'line':x['line'],'end_line':x['end_line']} for x in matches]
        e['normalized_sha256']=hashlib.sha256(d['normalized'].encode()).hexdigest()
        e['compiled_dependency']=bool(kernel_names)
        e['matched_required_names']=sorted(set(kernel_names))
        if not kernel_names:
            support_names={
                'Drk.FPL.IntrinsicGeneratorRecursion.pairBlock_outer': 'Referenced explicitly by unchanged simp only proof text; reflexive body erased from compiled proof dependencies.',
                'Drk.FPL.KernelJetCarrier.jetMap_apply': 'Referenced explicitly by unchanged simp only proof text; reflexive body erased from compiled proof dependencies.',
                **{'Drk.FPL.QuaternionicCompactNormCubic.probe_'+suffix: 'Retained original simp registration used by the unchanged four-probe proof elaboration; reflexive body erased from compiled proof dependencies.' for suffix in ['zero','one','two','three']},
            }
            if q in support_names:
                e['retention_category']='elaboration_support'
                e['retention_reason']=support_names[q]
            elif q is None and module=='Drk.Papers.NoFreeParameters.KernelMixedResponse' and 'NormedSpace' in d['normalized']:
                e['retention_category']='elaboration_support'
                e['retention_reason']='Retained original local NormedSpace instance supplies the original derivative proof elaboration context.'
            elif q in {'Drk.FPL.OctonionicConvolutionReturn.no_compact_branch', 'Drk.FPL.QuaternionicCandidateRuleExclusion.no_branch'}:
                e['retention_category']='unused_convenience_wrapper'
                e['retention_reason']='Not in compiled dependency closure and no remaining external source reference; removable sibling.'
            else:
                e['retention_category']='requires_review'
                e['retention_reason']='Not matched to the compiled dependency closure or known elaboration helpers.'
        else:
            e['retention_category']='compiled_proof_dependency'
        if not matches:mismatches.append({'module':module,**e})
        if not kernel_names:unrequired.append({'module':module,**e})
        entries.append(e);total+=1;anon+=(q is None);structs+=(d['kind'] in ('structure','class','inductive'))
    allmods.append({'module':module,'path':str(rel),'original_sha256':hashlib.sha256(otext.encode()).hexdigest(),'copy_sha256':hashlib.sha256(ctext.encode()).hexdigest(),'declarations':entries})
result={'schema':1,'date':'2026-10-23','scope':'read-only source comparison of retained paper-support modules','original_root':str(originalroot),'copy_root':str(copyroot),'method':'Extract top-level named declarations and instances, keeping whole structure/inductive fields; erase Lean comments with nested-comment and string awareness; normalize whitespace; compare complete declaration blocks to original blocks. Compare qualified names and private suffixes to the final compiled dependency closure; anonymous instances use original source ranges. No Lean build is performed.','limitations':['This source audit does not replace the final Lean build or prove that removed imports preserve elaboration.','Namespace/section/universe/variable setup is not itself a declaration block; final elaboration is required to validate inferred parameters and instance resolution.','Declarations generated by structures/definitions are covered by preservation of their complete source declaration, not individually source-extracted.','Source blocks nested in unsupported metaprogramming commands would require separate review; retained files use ordinary top-level declarations.'],'module_count':len(allmods),'declaration_count':total,'anonymous_instances':anon,'structure_class_inductive_count':structs,'matched_count':total-len(mismatches),'mismatch_count':len(mismatches),'not_in_compiled_dependency_count':len(unrequired),'elaboration_support_count':sum(x['retention_category']=='elaboration_support' for x in unrequired),'unused_wrapper_count':sum(x['retention_category']=='unused_convenience_wrapper' for x in unrequired),'unclassified_count':sum(x['retention_category']=='requires_review' for x in unrequired),'mismatches':mismatches,'not_in_compiled_dependency':unrequired,'modules':allmods}
(audit/'declaration-preservation-pass3.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['module_count','declaration_count','anonymous_instances','structure_class_inductive_count','matched_count','mismatch_count','not_in_compiled_dependency_count']},indent=2))
for x in mismatches:print('MISMATCH',x['module'],x['name'],x['line'])
for x in unrequired:print('NONDEPENDENCY',x['module'],x['name'],x['line'],x['preservation'])
