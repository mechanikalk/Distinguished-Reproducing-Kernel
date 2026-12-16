"""Offline audit and optional packaging. A new kernel check is replay_triangles.py."""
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
from replay_triangles import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

FILES = ([m+'.lean' for m in MODULES] +
    'ReturnSubplane.zip README.md earlier-triangles.md replay_triangles.py check_triangles.py lean.sh lean_path.txt forbidden.txt '
    'triangles-input.txt triangles-replay.log triangles-audit.json triangles-inventory.md triangles-inputs.md triangles-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'ReturnSubplane.zip') as z:
        prev=json.loads(z.read(PREV+'subplane-history.json'))
    groups=prev['classes']
    counts=Counter(groups.values())
    require(len(groups)==7343 and counts==Counter(primary=4269,energy=36,legacy=320,
        replaced=35,helper_replaced=112,type_repaired=33,open_repaired=9,trace_recovered=18,accept_recovered=21,open_types=2271,arith_recovered=63,quotient_recovered=1,open_filtered=153,open_search=2),
        'historical partition')
    require({n for n,k in groups.items() if k.startswith('open_') or k.endswith('replaced')}.isdisjoint(
        n for n,m,k,t in a['entries']), 'historical axiom-dependent proof')
    return json.dumps(dict(archive=DIGEST,counts=counts,classes=groups),sort_keys=True,indent=1)+'\n'

def comparison(a):
    items = [
    [
        "gramMatrix_affine pairEta_affine normalizedGramDeterminant_affine",
        "tg_form tg_eta tg_det tg_model_metric_iff",
        "The native definitions start at affine lifts and expand the determinant directly. The general comparison of coordinate representations remains separate."
    ],
    [
        "normalized_gram_identity signed_three_point_gram_identity normalized_gram_identity_realPart",
        "tg_gram_identity tg_gram_trace",
        "The six signed terms give the affine identity. The trace uses the involution. Its interpretation as twice the real part over ℂ is outside this proof."
    ],
    [
        "first_gram second_gram first_normalizedDet second_normalizedDet first_omega second_omega first_omega_ne_zero second_omega_ne_zero",
        "tg_example tg_data_distinct",
        "The witnesses use the same family of small radii on both signs, with different compact coordinates from the historical example. Individual matrix and cyclic values from the old examples are not asserted."
    ],
    [
        "pairPacket_from_gram normalizedDet_from_gram",
        "tg_eta tg_gram tg_det",
        "The entries are defined by the expanded formulas. No matrix library is used."
    ],
    [
        "first_affine_coordinate second_affine_coordinate affineTail_lift first_affine second_affine",
        "tg_form",
        "Both coordinates are affine by construction. The conversion from homogeneous vectors is omitted."
    ],
    [
        "first_chart second_chart first_domain second_domain first_independent second_independent first_legal second_legal",
        "tg_ex_inside tg_data tg_data_nondegenerate tg_base_gram",
        "The example provides nonzero diagonal norms, domains and nonzero determinants. These are algebraic checks on the new witnesses. Analytic chart predicates and the earlier coordinate identities are separate."
    ],
    [
        "same_pair_moduli different_determinants realizable_counterexamples no_pair_modulus_rule different_real_omega distinct_conjugation_orbits",
        "tg_data_distinct tg_gram_pair_iff tg_witness",
        "The two triangles agree in the chosen sign and differ in both determinants. Their cyclic products differ up to conjugation. The measurement and orthogonality distinction extends to every marked return plane."
    ],
    [
        "omega_normSq norm_omega_of_pairPacket determinant_of_pairPacket_realOmega",
        "tg_omega_norm tg_gram_pair_iff",
        "The norm squared and trace versions are proved on all legal affine inputs. No real square-root norm is needed."
    ],
    [
        "omega_of_pairPacket_phase determinant_of_pairPacket_phase different_phaseClasses legal_phase_counterexamples",
        "tg_gram_orbit_iff tg_data_distinct",
        "Conjugacy of normalized cyclic products is used directly. No equivalence with the function into Real.Angle is claimed."
    ],
    [
        "phaseClass_rescaling phaseClass_antiunitary",
        "",
        "Homogeneous rescaling and the angle action of a signed antiunitary remain outside the affine proof."
    ],
    [
        "omega_zero_of_pairProduct_zero determinant_fixed_on_zero_product_fiber",
        "tg_omega_zero tg_zero_fibre",
        "Zero product forces the cyclic term to vanish and the determinant to be constant for fixed readings of either sign."
    ],
    [
        "zeroProduct_gram zeroProduct_legal zeroProduct_pairPacket zeroProduct_omega zeroProduct_normalizedDet zeroProduct_fiber_determinant not_every_legal_compact_fiber_varies",
        "tg_zero_sample tg_half",
        "The same three affine lifts realize the readings (0, 1/4, 1/4) with nonzero area and zero cyclic product. Every compact triangle with these readings has determinant 1/2. The six-term calculation avoids equality of matrix functions."
    ]
]
    classes = json.loads(history(a))['classes']
    earlier = {n for n in classes if n.startswith(('Concise.GramTriangle.', 'Concise.TrianglePhase.'))}
    helpers={n for n in earlier if n.count(".")>2}
    earlier-=helpers
    require(len(helpers)==32,"helper coverage")
    paths = {name.split('.')[-1]: name for name in earlier}
    matched = [n for row in items for n in row[0].split()]
    require(len(matched)==len(set(matched))==53 and {paths[k] for k in matched}==earlier,
            'historical triangle coverage')
    require(all(classes[n]=='open_types' for n in earlier),'historical triangle status')
    names={}
    for m in MODULES:
        for j,s in enumerate((ROOT/(m+'.lean')).read_text().splitlines(),1):
            if s.startswith(('theorem ','def ')):
                names[s.split()[1]]=m+'.lean#L'+str(j)
    out=['# Earlier triangle statements and the affine proofs','',
         'The historical ledger still marks these exact 53 signatures as open. '
         'They use the earlier homogeneous, complex or analytic definitions. '
         'The entries below compare mathematical content only. '
         'The links lead to the proofs. All their signatures are in the [inventory](triangles-inventory.md).','']
    for ix,(old,new,comment) in enumerate(items,1):
        require(set(new.split())<=set(names),'missing native reference')
        out += ['## '+str(ix)+'. '+old.split()[0].replace('_',' '),'',comment,'']
        if new:
            out+=[' · '.join('['+n+']('+names[n]+')' for n in new.split()),'']
        out += ['- `'+paths[n]+'`' for n in old.split()]+['']
    out+=['## Additional generated entries','',
          'These 32 auxiliary declarations keep their earlier ledger classifications.','']
    out+=['- `'+k+'` · `'+classes[k]+'`' for k in sorted(helpers)]
    return '\n'.join(out)+'\n'

def short(text):
    stripped = re.sub(r'Concise\.NativeIncidence(?:Plane|Diagram)\.(?:[a-zA-Z0-9_]+\.)*([a-zA-Z0-9_]+)', r'\1', text)

    return textwrap.fill(' '.join(stripped.split()), width=98, subsequent_indent='  ',
        break_long_words=False,break_on_hyphens=False)

def inventory(a):
    out = ['# New statements and definitions', '',
        'The statements use the local notation of the source modules. The links give the source lines. '
        'Every entry has an empty axiom list. The full dependency signatures, including imported '
        'declarations, are in [triangles-audit.json](triangles-audit.json).', '']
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
    out=['# Projective spread and comparison of two edges','',
        'The [comparison](ReturnTriangleRadius.lean#L47) requires an actual common reading. '
        'The signed form, product, conjugation and inverse are all incidence relations. '
        'The following definitions come from the [dependency audit](triangles-audit.json).','']
    body_names={n for n,b in a['bodies']}
    require({n.split('.')[-1] for n in body_names}==set(
        'IntrinsicSum Origin ProjectivePairing ProjectivePlus ProjectiveScale ProjectiveTimes Radial Same SameRow denom form inverse metric minus opposite pairing plus spread star tg_side times'.split()),'input definitions')
    def order(pair):
        return (0 if pair[0].endswith('.tg_side') else 1,pair[0])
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
    sizes={"basis": 62, "plain": 66, "direct": 2146, "weak": 2281, "chain": 2316, "readings": 8584, "operators": 9125}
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
    log=(ROOT/'triangles-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'triangles-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'triangles-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('ReturnTriangle*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+8==84,'root declarations')
    require(all("'"+n+"' does not depend on any axioms" in log for n in roots),'printed axiom lists')
    entries={n:(m,k,s) for n,m,k,s in d['entries']}
    owners=set(d['owners'])
    counts=Counter(k for m,k,t in entries.values())
    require(len(entries)==len(d['entries'])==d['declarations'] and set(m for m,k,t in entries.values())==owners
        and d['proofs']==counts['theorem'] and not (set(counts)-{'theorem','definition','opaque','constructor','inductive','recursor'})
        and all(s.strip() for m,k,s in entries.values()),'submitted entries')
    require(len(d['generated'])==len(set(d['generated'])), 'duplicate recursors')
    require(len(d['basis'])==sizes['basis'] and len(d['bodies'])==21
        and not any(n.endswith('.script_sign_model') for n in entries),'incidence and model coverage')
    require(not counts['opaque'] and not any(n.startswith("Quot") for n in entries),'opaque or quotient')
    require(set(roots) <= entries.keys() and set(d['basis'])<=set(d['direct'])<=entries.keys()
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'tg_side' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
    require(set(roots).intersection(d['basis'])=={NS+'tg_side'},'measurement predicate')
    require(set(d['basis'])-{n for n,b in d['bodies']}==
        set('And And.intro Bool Bool.casesOn Bool.decEq Bool.decEq.match_1 Bool.false Bool.noConfusion Bool.noConfusionType Bool.rec Bool.true Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.mk Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.mk Decidable Decidable.casesOn Decidable.isFalse Decidable.isTrue Decidable.rec DecidableEq Eq Eq.ndrec Eq.rec Eq.refl Exists Exists.intro False Iff Iff.intro Not Or Or.inl Or.inr PUnit PUnit.unit Unit Unit.unit instDecidableEqBool ite rfl'.split()),'input primitives')
    for name,need in [
            ('basis','tg_side'),
            ('plain','tg_readout tg_side'),
            ('direct','tg_radius tg_joint tg_quad_iff tg_quad_labels tg_labels tg_mixed tg_transfer tg_bridge'),
            ('weak','tg_gram_identity tg_gram_orbit_iff tg_omega_norm tg_omega_zero tg_zero_fibre tg_zero_sample tg_half'),
            ('chain','tg_recover tg_joint tg_model_metric_iff tg_gram_orbit_iff tg_data_distinct tg_example'),
            ('readings','tg_selection tg_law_readout tg_witness tg_bridge tg_joint tg_mixed rf_selection gp_exists ge_first_generated'),
            ('operators','tg_distinct tg_record tg_selection tg_readout cu_examples')]:
        reach=set(d[name])
        require(len(reach)==sizes[name] and {NS+n for n in need.split()}<=reach<=entries.keys(),
                name+' dependency scope')
        if name in ('plain','basis'):
            require(reach<=set(d['direct']),'concrete dependency in comparison tests')
        if name in ('weak','chain','readings'):
            require(not {n.split('.')[-1] for n in reach} & set(
                'ge_second ge_strict cu_joint cu_history cu_with cu_without cu_floor'.split()),
                'larger example in universal proof')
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
        with zipfile.ZipFile(ROOT/'ReturnSubplane.zip') as z:
            z.extractall(tmp)
        subprocess.run([sys.executable,'-B','check_subplane.py'], cwd=Path(tmp)/PREV, check=True)
    for f,s in [('earlier-triangles.md',comparison(d)),('triangles-inventory.md',inventory(d)),('triangles-inputs.md',basis(d,entries)),('triangles-history.json',history(d))]:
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
    path=ROOT/'ReturnTriangles.zip'
    prefix='work-intrinsic-return-triangles/'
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
