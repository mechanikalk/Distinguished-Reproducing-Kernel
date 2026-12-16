"""Offline audit and optional packaging. A new kernel check is replay_product.py."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile
import textwrap
import tempfile
from replay_product import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

FILES = ([m+'.lean' for m in MODULES] +
    'ReturnMacneille.zip README.md replay_product.py check_product.py lean.sh lean_path.txt forbidden.txt '
    'product-input.txt product-replay.log product-audit.json product-inventory.md product-inputs.md product-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'ReturnMacneille.zip') as z:
        prev=json.loads(z.read(PREV+'macneille-history.json'))
    groups=prev['classes']
    counts=Counter(groups.values())
    require(len(groups)==7343 and counts==Counter(primary=4269,energy=36,legacy=320,
        replaced=35,helper_replaced=112,type_repaired=33,open_repaired=9,trace_recovered=18,accept_recovered=21,open_types=2271,arith_recovered=63,quotient_recovered=1,open_filtered=153,open_search=2),
        'historical partition')
    require({n for n,k in groups.items() if k.startswith('open_') or k.endswith('replaced')}.isdisjoint(
        n for n,m,k,t in a['entries']), 'historical axiom-dependent proof')
    return json.dumps(dict(archive=DIGEST,counts=counts,classes=groups),sort_keys=True,indent=1)+'\n'

def short(text):
    stripped = re.sub(r'Concise\.NativeIncidence(?:Plane|Diagram)\.(?:[a-zA-Z0-9_]+\.)*([a-zA-Z0-9_]+)', r'\1', text)

    return textwrap.fill(' '.join(stripped.split()), width=98, subsequent_indent='  ',
        break_long_words=False,break_on_hyphens=False)

def inventory(a):
    out = ['# New statements and definitions', '',
        'The statements use the local notation of the source modules. The links give the source lines. '
        'Every entry has an empty axiom list. The full dependency signatures, including imported '
        'declarations, are in [product-audit.json](product-audit.json).', '']
    for m in MODULES:
        lines=(ROOT/(m+'.lean')).read_text().splitlines()
        out += ['## '+m,'']
        rows={r['name'].removeprefix(NS):r for r in a['rows'] if r['module']==m}
        for i,line in enumerate(lines,1):
            if not line.startswith(('theorem ', 'def ')):
                continue
            ident=line.split()[1]
            row=rows[ident]
            declaration='\n'.join(lines[i-1:]).split('\n\n',1)[0]
            signature=declaration
            if row['kind']=='theorem':
                # Exclude the proof, including inline term proofs. Keep the let
                # bindings which belong to the statement.
                end=re.search(r'(?m)^(?!.*\blet\s)[^\n]*?( :=)(?:\s|$)', declaration)
                require(end is not None, 'unparsed proof of '+ident)
                signature=declaration[:end.start(1)]
            out+=['### ['+ident+']('+m+'.lean#L'+str(i)+')', '', row['kind'].capitalize(),
                '', '```lean', signature, '```','']
    return '\n'.join(out)

def basis(a, entries):
    out=['# Inputs of the comparison states and their operations','',
        'The [product](ReturnProdBase.lean#L51) uses the recovered self-adjoint order. '
        'This lists all dependencies of the six arithmetic and diagonal definitions '
        'in the [dependency audit](product-audit.json). The proofs of their '
        'properties use more resources.','']
    body_names={n for n,b in a['bodies']}
    require({n.split('.')[-1] for n in body_names}==set(
        'Adjoint Corner Grid IntrinsicSum NormBelow NormLess NormTest Origin Plus ProjectivePairing ProjectivePlus ProjectiveScale Radial Same SameRow SquareValue Times lub_upper mc_hull mc_point mc_pos mc_state mc_sum pairing plus pm_channels pm_live pm_mul pm_raw pm_reciprocal pm_third'.split()),'input definitions')
    def order(pair):
        return (0 if pair[0].endswith('.pm_mul') else 1,pair[0])
    for n,b in sorted(a['bodies'],key=order):
        m,k,t=entries[n]
        out+=['## '+n.split('.')[-1],'','`'+m+'` · '+k,'','```lean',short(t),short(b),'```','']
    out += ['## Other declarations','']
    for n in sorted(set(a['basis'])-body_names):
        m,k,t=entries[n]
        out += ['* `'+n+'` · '+k+' in `'+m+'`']
        if n.endswith('.mk'):
            out+=['','```lean',short(t),'```','']
    return '\n'.join(out)+'\n'

def check(write):
    sizes={"basis":49,"plain":42,"direct":7056,"chain":1437,"weak":1177,"operators":9656,"readings":3207,"line":2975}
    src,roots=assemble()
    for m in MODULES:
        source = (ROOT/(m+'.lean')).read_text()
        # All docstrings here are unnested and start on their own line.
        code = re.sub(r'^/-[-! ](?:(?!/-|-/).)*?-/$', '', source, flags=re.M|re.S)
        require('/-' not in code and '-/' not in code, m+' unsupported block comment')
        lines = code.splitlines()
        # The declared roots are the complete public source surface, including definitions.
        declared = [x.split()[1] for x in lines if x.startswith(('theorem ', 'def '))]
        require([NS+n for n in declared] == [n for n in roots if roots[n][0]==m], m+' root inventory')
        require(not any(re.search(r'^\s*(?:private |noncomputable |protected )?(?:axiom|opaque|unsafe|partial|lemma|instance|inductive|structure|class|abbrev|example)\b|\b(?:sorry|admit)\b', x)
                        for x in lines),m+' unexpected declarations or placeholders')
    log=(ROOT/'product-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'product-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'product-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('ReturnProd*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+8==115,'root declarations')
    require(all("'"+n+"' does not depend on any axioms" in log for n in roots),'printed axiom lists')
    entries={n:(m,k,s) for n,m,k,s in d['entries']}
    owners=set(d['owners'])
    counts=Counter(k for m,k,t in entries.values())
    require(len(entries)==len(d['entries'])==d['declarations'] and set(m for m,k,t in entries.values())==owners
        and d['proofs']==counts['theorem'] and not (set(counts)-{'theorem','definition','opaque','constructor','inductive','recursor'})
        and all(s.strip() for m,k,s in entries.values()),'submitted entries')
    require(len(d['generated'])==len(set(d['generated'])), 'duplicate recursors')
    require(len(d['basis'])==sizes['basis'] and len(d['bodies'])==31
        and not any(n.endswith('.script_sign_model') for n in entries),'incidence and model coverage')
    require(not counts['opaque'] and not any(n.startswith("Quot") for n in entries),'opaque or quotient')
    require(set(roots) <= entries.keys() and set(d['basis'])<=set(d['direct'])<=entries.keys()
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'pm_mul' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
    require(set(roots).intersection(d['basis'])=={NS+n for n in
        'pm_raw pm_mul pm_live pm_reciprocal pm_third pm_channels'.split()},'state definitions')
    require(set(d['basis'])-{n for n,b in d['bodies']}==
        set('And And.intro Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.mk Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.mk Eq Eq.refl Exists Exists.intro False Iff Iff.intro Ne Not Or Or.inl Or.inr'.split()),'input primitives')
    for name,need in [
            ('basis','pm_channels pm_reciprocal pm_live pm_third pm_raw pm_mul mc_hull mc_pos mc_sum mc_point'),
            ('plain','pm_mul pm_live'),
            ('weak','pm_point pm_one pm_zero_mul pm_comm pm_assoc pm_distrib pm_sqrt pm_cube pm_third_inv pm_witness pm_zero_cost pm_total_cost pm_open_complete pm_fit'),
            ('chain','pm_inverse_iff pm_inverse_cost pm_search_iff pm_match pm_ratio pm_radii_unique pm_radii_real pm_cancel pm_twin pm_unique pm_witness'),
            ('line','pm_six pm_positive_span pm_diagonal_span pm_same_values pm_diagonal_line mc_diagonal mc_ball'),
            ('readings','pm_diagonal_line pm_native pm_compact pm_boundary pm_range pm_from_root mc_principal_root mc_ball'),
            ('operators','pm_fold_line pm_pair pm_small_gap pm_class pm_record pm_local_iff pm_local_closed pm_window pm_match mc_pair'),
            ('direct','pm_diagonal_line pm_fit pm_ratio pm_distrib pm_twin pm_match pm_native pm_boundary pm_small_gap pm_shift pm_undo pm_inverse_cost pm_inverse_iff pm_complete pm_local')]:
        reach=set(d[name])
        require(len(reach)==sizes[name] and {NS+n for n in need.split()}<=reach<=entries.keys(),
                name+' dependency scope')
        if name in ('basis','plain','weak'):
            require(not any(n.split('.')[0] in {'Bool','Nat','Int','OfNat','Add','HAdd','Decidable','Quot'} for n in reach), 'external operation in test')
        if name in ('plain','basis','weak','chain','readings','line'):
            require(reach<=set(d['direct']),'concrete dependency in product tests')
        if name in ('weak','chain','readings','line'):
            require(not {n.split('.')[-1] for n in reach} & set(
                'ge_second ge_strict cu_joint cu_with cu_without cu_floor hr_with hr_without hr_counter rv_counter mc_pair mc_first mc_second'.split()),
                'larger example in universal proof')
    require(not {NS+n for n in
        'dy_law dy_full dy_logic lim_strict lim_rise lim_ready lub_decided lub_complete hr_lpo hr_search hr_logic hr_class hr_counter'.split()}
        & (set(d['weak'])|set(d['chain'])|set(d['readings'])), 'unexpected completeness or search requirement')
    require(not any(n.split('.')[0] in {'Nat','Int','OfNat','Add','Mul','HAdd','HMul','Sub','HSub','Div','HDiv','Quot'} for n in d['line']), 'external arithmetic in diagonal generation')
    require(set(d['line']) <= set(d['readings']) and not {NS+n for n in 'hr_bounded pm_local rg_decays pm_monotone_search mc_state'.split()} & set(d['line']), 'extra hypotheses in diagonal generation')
    require(NS+'hr_bounded' not in d['weak'],'unexpected bound by marks in basic arithmetic')
    require(not {NS+n for n in 'lub_complete lub_table lub_logic_split lub_weak_em lub_binary_iff lub_split lim_full_split lim_two lim_ready'.split()}
        & set(d['readings']), 'unrestricted bounds or logical split in conditional classification')
    require(not {NS+n for n in ['pm_local', 'pm_local_iff', 'pm_class', 'pm_monotone_search']} &
        (set(d['weak'])|set(d['readings'])), 'local representation or search test in the radius law')
    require(not any(n.startswith(('Concise.FieldModel.','Concise.ClaudeModel.')) for n in d['direct']), 'model in general result')
    require(not any(n.startswith(('Mathlib','Drk','Energy')) for n in owners|set(d['source_imports'])|entries.keys())
        and not {'Classical.choice','Quot.sound','propext','sorryAx'} & entries.keys()
        and set(d['excluded'])==set((ROOT/'forbidden.txt').read_text().split())
        and owners.isdisjoint(d['excluded']+['thermal.ThermalUnit','thermal.ReturnBudget']),'exclusions')
    require(d['imports']==d['trust']==0 and len(entries)+len(set(d['generated']))==d['checked'] and
        not set(d['generated']) & entries.keys() and 'Corrupted proof rejected' in log and
        'Checked '+str(d['checked'])+' declarations at trust level zero.' in log,'replay')
    require(all(any(l.startswith('Verified '+str(d['proofs'])+' '+s) for l in log)
        for s in ['verified-bit','first-step','finite-depth']),'proof recording')
    with tempfile.TemporaryDirectory() as tmp:
        with zipfile.ZipFile(ROOT/'ReturnMacneille.zip') as z:
            z.extractall(tmp)
        subprocess.run([sys.executable,'-B','check_macneille.py'], cwd=Path(tmp)/PREV, check=True)
    for f,s in [('product-inventory.md',inventory(d)),('product-inputs.md',basis(d,entries)),('product-history.json',history(d))]:
        if write:
            (ROOT/f).write_text(s)
        require((ROOT/f).read_text()==s,f)
    manifest=''.join(sha((ROOT/f).read_bytes())+'  '+f+'\n' for f in sorted(FILES))
    if write:
        (ROOT/'SHA256SUMS').write_text(manifest)
    require(manifest==(ROOT/'SHA256SUMS').read_text(),'file hashes')
    print(f"Checked {len(roots)} roots and {len(entries)} submitted declarations including {d['proofs']} proofs.")
    print('The historical ledger retains 4,908 of 7,343 statements. 2,435 remain.')

def pack():
    path=ROOT/'ReturnProduct.zip'
    prefix='work-intrinsic-return-cut-product/'
    names=sorted(FILES+['SHA256SUMS'])
    with zipfile.ZipFile(path,'w',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for f in names:
            z.write(ROOT/f,prefix+f)
    with zipfile.ZipFile(path) as z:
        require(z.testzip() is None and z.namelist()==[prefix+f for f in names] and
            all(z.read(prefix+f)==(ROOT/f).read_bytes() for f in names),'archive integrity')
    print(len(names),'files',sha(path.read_bytes()),path.name)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--save',action='store_true',help='regenerate inventories and checksums')
    p.add_argument('--pack',action='store_true')
    args=p.parse_args()
    check(args.save)
    if args.pack:
        pack()
