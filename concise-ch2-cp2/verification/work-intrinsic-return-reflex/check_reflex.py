"""Offline audit and optional packaging. A new kernel check is replay_reflex.py."""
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
from replay_reflex import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

FILES = ([m+'.lean' for m in MODULES] +
    'ReturnExposure.zip README.md replay_reflex.py check_reflex.py lean.sh lean_path.txt forbidden.txt '
    'reflex-input.txt reflex-replay.log reflex-audit.json reflex-inventory.md reflex-inputs.md reflex-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'ReturnExposure.zip') as z:
        prev=json.loads(z.read(PREV+'exposure-history.json'))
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
        'declarations, are in [reflex-audit.json](reflex-audit.json).', '']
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
    out=['# Inputs to the common scale condition','',
        'These are the dependencies of [rf_law](ReturnReflexGauge.lean#L47). The first argument Q '
        'is a binary relation on points. The two other inputs are a reference point e and origin o. '
        'The [two readings](ReturnReflexSigned.lean#L45) are defined without a marked second point.','',
        'Lean printed the types and bodies below. Namespace prefixes are shortened. The two '
        'structure constructors spell out the required fields. The [audit](reflex-audit.json) '
        'also traces the two computations, their direct proofs, the observation in either '
        'polarity, the comparison standard, the degree test and the recording procedure.','']
    body_names={n for n,b in a['bodies']}
    require({n.split('.')[-1] for n in body_names}==set(
        'Aligned LineMotion Origin ProbeHit Radial Same SameRow Thin ev_link ev_step ev_test pj_axis rf_gauge rf_law sc_base sc_pair sc_shift sc_turn sx_quiet'.split()),'input definitions')
    def order(pair):
        return (0 if pair[0].endswith('.rf_law') else 1,pair[0])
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
    src,roots=assemble()
    for m in MODULES:
        source = (ROOT/(m+'.lean')).read_text()
        # All docstrings here are unnested and start on their own line.
        code = re.sub(r'^/-[-!](?:(?!/-|-/).)*?-/$', '', source, flags=re.M|re.S)
        require('/-' not in code and '-/' not in code, m+' unsupported block comment')
        lines = code.splitlines()
        # The declared roots are the complete public source surface, including definitions.
        declared = [x.split()[1] for x in lines if x.startswith(('theorem ', 'def '))]
        require([NS+n for n in declared] == [n for n in roots if roots[n][0]==m], m+' root inventory')
        require(not any(re.search(r'^\s*(?:private |noncomputable |protected )?(?:axiom|opaque|unsafe|partial|lemma|instance|inductive|structure|class|abbrev|example)\b|\b(?:sorry|admit)\b', x)
                        for x in lines),m+' unexpected declarations or placeholders')
    log=(ROOT/'reflex-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'reflex-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'reflex-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('ReturnReflex*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+18==96,'root declarations')
    require(all("'"+n+"' does not depend on any axioms" in log for n in roots),'printed axiom lists')
    entries={n:(m,k,s) for n,m,k,s in d['entries']}
    owners=set(d['owners'])
    counts=Counter(k for m,k,t in entries.values())
    require(len(entries)==len(d['entries'])==d['declarations'] and set(m for m,k,t in entries.values())==owners
        and d['proofs']==counts['theorem'] and not (set(counts)-{'theorem','definition','opaque','constructor','inductive','recursor'})
        and all(s.strip() for m,k,s in entries.values()),'submitted entries')
    require(len(d['generated'])==len(set(d['generated'])), 'duplicate recursors')
    require(len(d['basis'])==37 and len(d['bodies'])==19
        and not any(n.endswith('.script_sign_model') for n in entries),'incidence and model coverage')
    require(not counts['opaque'] and not any(n.startswith("Quot") for n in entries),'opaque or quotient')
    require(set(roots) <= entries.keys() and set(d['basis'])<=set(d['direct'])<=entries.keys()
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'rf_law' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
    require(set(roots).intersection(d['basis'])=={NS+n for n in
            'rf_gauge rf_law'.split()},'binary test')
    profile='Concise.NativeIncidenceDiagram.LocalBook.Profile.'
    require(set(d['basis'])-{n for n,b in d['bodies']}==
        set('And And.intro Eq Eq.refl Exists Exists.intro False Iff Iff.intro Ne Not Or Or.inl Or.inr'.split()) |
        {profile+n for n in ['Dilation','Dilation.mk','Generation.Parallel','Generation.Parallel.mk']},
        'logical declarations and structures')
    for name,need,size in [
            ('basis','rf_law rf_gauge',37),
            ('plain','rf_observe rf_exact rf_silent_image rf_axis rf_action rf_value rf_inverse rf_partner rf_cycle rf_reproduce',32),
            ('weak','rf_solution rf_law rf_exact rf_gauge rf_other rf_action rf_cycle rf_partner rf_value',52),
            ('chain','rf_standard rf_pull rf_test',25),
            ('readings','rf_signed rf_rigid rf_labels rf_detector rf_rule_of rf_exact_iff rf_reproduce_iff rf_stationary rf_affine rf_contact rf_force rf_unique rf_comparison rf_all_probes rf_factor rf_readout rf_inverse_iff rf_cycle_iff rf_returns rf_gauge rf_any rf_pull_iff',1988),
            ('operators','rf_degree rf_law_iff rf_grow rf_record rf_selection rf_again rf_forward rf_rigid rf_signed',6727)]:
        reach=set(d[name])
        require(len(reach)==size and {NS+n for n in need.split()}<=reach<=set(d['direct']),
                name+' dependency scope')
        leaf={n.split('.')[-1] for n in reach}
        if name in ('basis','plain','weak','chain'):
            require(not leaf & set('Abelian Times Start Dual WholeComparison Spine Anchor Plus gr_return Cube Partners ReturnsAt Power power ev_input pj_law pj_bound pj_one pj_support pj_trial pj_three ReadQ cl_full cl_larger sx_next sc_read FullReply Expands Batch Field Recorded Area Volume Trial SaturatedRead JointRead JointTrack JointStop Scan kp_seed IntrinsicSum ProbeSum ev_pull ev_measure ev_local ev_shared ev_kernel ev_partner ev_relay ev_deflect ev_effect ev_law ev_site sh_table rf_rule SameProbes ProbeSymmetry ProjectiveScale'.split()),name+' downstream assumptions')
            require({'ev_test','ev_step','Same','Origin','Radial'} <= leaf,name+' incidence tests')
        if name=='basis':
            require(not leaf & {'rf_axis','rf_action','rf_observe','rf_cycle','rf_exact','rf_reproduce','rf_pull'}
              and {'sc_base','pj_axis','ev_link','Dilation','sc_pair','sc_turn'}<=leaf,'marked law')
        if name=='plain':
            require({'ev_link','Agree','SameRow'}<=leaf and not leaf & {'rf_law','rf_gauge','rf_pull','rf_standard','Dilation','sc_base','Bridge'},'direct evaluator')
        if name=='weak':
            require((set(d['basis']) | (set(d['plain'])-{NS+'rf_observe'})) - {n for n in d['plain'] if n.endswith('.Agree')} <= reach
                and {'Bridge','DistinctAxis','ir_carry'}<=leaf,'change of polarity')
        if name=='chain':
            require(not leaf & {'rf_exact','rf_law','rf_gauge','ev_link','rf_reproduce'} and 'Dilation' in leaf,'comparison candidates')
        if name=='readings':
            require(not leaf & set('JointRead JointStop JointTrack Scan Density Finished RoundTrip FullReply ReturnsAt WholeComparison pj_law pj_bound pj_one pj_support ev_start cl_full'.split())
                and {'Area','Spine','Abelian','Cube','Dual','IntrinsicSum','Recorded','Volume','Trial'}<=leaf,'forward proof')
    require({NS+n for n in 'rf_closed rf_real_closed rf_gap_closed rf_judgment rf_record rf_any rf_degree rf_signed rf_observe rf_solution rf_square rf_axial rf_selection rf_again rf_rigid rf_labels rf_exact_iff rf_grow rf_old'.split()}<=set(roots),'recovery')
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
        with zipfile.ZipFile(ROOT/'ReturnExposure.zip') as z:
            z.extractall(tmp)
        subprocess.run([sys.executable,'-B','check_exposure.py'], cwd=Path(tmp)/PREV, check=True)
    for f,s in [('reflex-inventory.md',inventory(d)),('reflex-inputs.md',basis(d,entries)),('reflex-history.json',history(d))]:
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
    path=ROOT/'ReturnReflex.zip'
    prefix='work-intrinsic-return-reflex/'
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
