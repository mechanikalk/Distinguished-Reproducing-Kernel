"""Offline audit and optional packaging. A new kernel check is replay_signed.py."""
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
from replay_signed import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

FILES = ([m+'.lean' for m in MODULES] +
    'ReturnBall.zip README.md replay_signed.py check_signed.py lean.sh lean_path.txt forbidden.txt '
    'signed-input.txt signed-replay.log signed-audit.json signed-inventory.md signed-inputs.md signed-history.json'.split())

SWAP = 'Audit.lean Historical.lean README.md SHA256SUMS Swap.lean check_swap.py front.txt.gz history-audit.json history-replay.log paths.json replay_swap.py swap-audit.json swap-replay.log'.split()
FILES += ['swap/'+name for name in SWAP]

def history(a):
    with zipfile.ZipFile(ROOT/'ReturnBall.zip') as z:
        prev=json.loads(z.read(PREV+'ball-history.json'))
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
        'declarations, are in [signed-audit.json](signed-audit.json).', '']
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
    out=['# Inputs of the signed product and comparison logic','',
        'The [signed product](ReturnSignedMaps.lean#L'+str(next(i for i,l in enumerate((ROOT/"ReturnSignedMaps.lean").read_text().splitlines(),1) if l.startswith("def sd_mul ")))+') extends multiplication through differences. '
        'Here are all dependencies of the seven definitions '
        'in the [dependency audit](signed-audit.json). The proofs of their '
        'properties use more resources.','']
    body_names={n for n,b in a['bodies']}
    require({n.split('.')[-1] for n in body_names}==set(
        'Adjoint Corner Grid NormBelow Plus Radial Same SquareValue Times lub_binary lub_upper mc_hull mc_neg mc_point mc_pos mc_real mc_state mc_sum pm_mul pm_raw sd_bit sd_eq sd_extend sd_fixed sd_map sd_mul sd_rep'.split()),'input definitions')
    def order(pair):
        return (0 if pair[0].endswith('.sd_mul') else 1,pair[0])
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
    sizes={"basis":40,"plain":36,"direct":7542,"chain":7451,"weak":1251,"operators":9649,"readings":1166,"line":1264}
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
    log=(ROOT/'signed-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'signed-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'signed-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('ReturnSigned*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+7==130,'root declarations')
    require(all("'"+n+"' does not depend on any axioms" in log for n in roots),'printed axiom lists')
    entries={n:(m,k,s) for n,m,k,s in d['entries']}
    owners=set(d['owners'])
    counts=Counter(k for m,k,t in entries.values())
    require(len(entries)==len(d['entries'])==d['declarations'] and set(m for m,k,t in entries.values())==owners
        and d['proofs']==counts['theorem'] and not (set(counts)-{'theorem','definition','opaque','constructor','inductive','recursor'})
        and all(s.strip() for m,k,s in entries.values()),'submitted entries')
    require(len(d['generated'])==len(set(d['generated'])), 'duplicate recursors')
    require(len(d['basis'])==sizes['basis'] and len(d['bodies'])==27
        and not any(n.endswith('.script_sign_model') for n in entries),'incidence and model coverage')
    require(not counts['opaque'] and not any(n.startswith("Quot") for n in entries),'opaque or quotient')
    require(set(roots) <= entries.keys() and set(d['basis'])<=set(d['direct'])<=entries.keys()
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'sd_mul' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
    require(set(roots).intersection(d['basis'])=={NS+n for n in
        'sd_eq sd_rep sd_map sd_extend sd_mul sd_bit sd_fixed'.split()},'seven definitions')
    require(set(d['basis'])-{n for n,b in d['bodies']}==
        set('And And.intro Eq Eq.refl Exists Exists.intro False Iff Iff.intro Not Or Or.inl Or.inr'.split()),'input primitives')
    for name,need in [
            ('basis','sd_eq sd_rep sd_map sd_extend sd_mul sd_bit sd_fixed'),
            ('plain','sd_mul sd_bit'),
            ('readings','sd_cases sd_and sd_or_unique sd_not_unique sd_bit_square sd_bit_eq sd_bit_present sd_reflection'),
            ('line','sd_assoc sd_point_iff sd_distrib sd_neg_pair sd_unit sd_reduced sd_inverse sd_domain_cost sd_signed_idem sd_congr sd_no_torsion'),
            ('weak','sd_inv_iff sd_cancel_iff sd_no_freeze_iff sd_live_iff sd_single_iff sd_idem_iff sd_no_freeze_idem sd_fixed_iff'),
            ('chain','sd_inverse_cost sd_total_cost sd_decide_cost sd_wem_lpo sd_frame_domain sd_joint sd_selection sd_closed sd_local_unique sd_unique_markov sd_search_unique sd_direct sd_local_iff sd_all_iff'),
            ('operators','sd_pair sd_record sd_gap sd_closed'),
            ('direct','sd_record sd_gap sd_selection sd_signed_idem sd_closed sd_bit_read sd_point_iff sd_unique sd_and sd_inverse')]:
        reach=set(d[name])
        require(len(reach)==sizes[name] and {NS+n for n in need.split()}<=reach<=entries.keys(),
                name+' dependency scope')
        if name in ('weak','line','readings'):
            require(not any(n.split('.')[0] in {'Nat','Int','OfNat','Add','HAdd','Mul','HMul','HSub','Sub','Quot'} for n in reach), 'external arithmetic in geometric argument')
        if name in ('basis','plain'):
            require(not any(n.split('.')[0] in {'Bool','Nat','Int','OfNat','Add','HAdd','Decidable','Quot'} for n in reach), 'external operation in test')
        if name in ('plain','basis','weak','chain','readings','line'):
            require(reach<=set(d['direct']),'concrete dependency in signed tests')
        if name in ('weak','chain','readings','line'):
            require(not {n.split('.')[-1] for n in reach} & set(
                'ge_second ge_strict cu_joint cu_with cu_without cu_floor hr_with hr_without hr_counter rv_counter mc_pair mc_first mc_second'.split()),
                'larger example in universal proof')
    for k in ('weak','readings','line'):
        require(not {NS+n for n in
            'dy_law dy_full dy_logic lim_strict lim_rise lim_ready lub_decided lub_complete hr_lpo hr_search hr_logic hr_class hr_counter hr_bounded pm_local rg_decays pm_monotone_search rv_return rv_closed'.split()}
            & set(d[k]), 'completeness, thermal or search dependency in '+k)
        require(not any(n.startswith(('Concise.FieldModel.','Concise.ClaudeModel.')) for n in d[k]), 'model in '+k)
    require(not {NS+n for n in 'hr_unbounded hr_single sd_mul sd_inv sd_no_shift'.split()} & set(d['readings']),
            'unneeded no-freeze dependency in bits')
    require(not any(n.startswith(('Concise.FieldModel.','Concise.ClaudeModel.')) for n in d['direct'])
            and not {NS+'lim_codes',NS+'lim_listing',NS+'lim_equivalence',NS+'pm_local_iff'} & set(d['direct']),
            'external scalar enumeration in general results')
    require(not any(n.startswith(('Mathlib','Drk','Energy')) for n in owners|set(d['source_imports'])|entries.keys())
        and not {'Classical.choice','Quot.sound','propext','sorryAx'} & entries.keys()
        and set(d['excluded'])==set((ROOT/'forbidden.txt').read_text().split())
        and owners.isdisjoint(d['excluded']+['thermal.ThermalUnit','thermal.ReturnBudget']),'exclusions')
    require(d['imports']==d['trust']==0 and len(entries)+len(set(d['generated']))==d['checked'] and
        not set(d['generated']) & entries.keys() and 'Corrupted proof rejected' in log and
        'Checked '+str(d['checked'])+' declarations at trust level zero.' in log,'replay')
    require(all(any(l.startswith('Verified '+str(d['proofs'])+' '+s) for l in log)
        for s in ['verified-bit','first-step','finite-depth']),'proof recording')
    subprocess.run([sys.executable,'-B','check_swap.py'], cwd=ROOT/'swap', check=True)
    with tempfile.TemporaryDirectory() as tmp:
        with zipfile.ZipFile(ROOT/'ReturnBall.zip') as z:
            z.extractall(tmp)
        subprocess.run([sys.executable,'-B','check_ball.py'], cwd=Path(tmp)/PREV, check=True)
    for f,s in [('signed-inventory.md',inventory(d)),('signed-inputs.md',basis(d,entries)),('signed-history.json',history(d))]:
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
    path=ROOT/'ReturnSigned.zip'
    prefix='work-intrinsic-return-signed-states/'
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
