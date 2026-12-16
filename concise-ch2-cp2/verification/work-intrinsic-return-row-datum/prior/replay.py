"""Generate an empty-kernel replay from the predecessor's reviewed checker."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse, gzip, hashlib, json, re, shutil, subprocess, tempfile

ROOT = Path(__file__).resolve().parent
NS = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.'
BASE = ROOT/'prior'
INHERITED = set()

def require(test,msg):
    if not test:
        raise ValueError(msg)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def modules():
    return {p.stem:p for p in sorted(ROOT.glob('*.lean'))}

def declarations():
    found = {}
    for module,p in modules().items():
        src = p.read_text()
        prefix = '.'.join(re.findall(r'^namespace ([\w.]+)',src,re.M))+'.'
        for kind,name in re.findall(r'^(def|abbrev|class|structure|instance|inductive|theorem) (\w+)',src,re.M):
            require(prefix+name not in found, name)
            found[prefix+name] = [module,kind]
    return found

def scopes():
    all_names = declarations()
    core = [n for n,(m,_) in all_names.items() if m!='ReturnOneModels']
    earlier = (BASE/'replay-input.txt').read_text()
    def grid(*names):
        return ['Concise.FiniteGrid.'+n for n in names]
    def joint(*names):
        return [NS+n for n in names]
    selected = {
        'literal':['Concise.ContactInput.datum'],
        'basis':joint('sgl_datum'),
        'motion':joint('still_base','still_weak_read'),
        'metric':joint('sgl_metric','sgl_unit','sgl_direction'),
        'radial':joint('sgl_required','sgl_distinct','sgl_pin'),
        'turn':joint('sgl_rotate','rcl_exact'),
        'frame':joint('sgl_exact','sgl_derived'),
        'equivalence':joint('sgl_previous'),
        'central':joint('zcn_two','zcn_return'),
        'cell':joint('sgl_one','sgl_one_iff','sgl_every'),
        'arithmetic':joint('sgl_arithmetic'),
        'solution':joint('sgl_fixed','sgl_equation'),
        'recovery':joint('sgl_full'),
        'recording':joint('sgl_membership'),
        'inhabited':joint('sgl_exists'),
        'geometry':['Concise.TransverseLab.Three.single_obstruction'],
        'dimension':['Concise.TransverseLab.Three.single_complex','Concise.TransverseLab.Three.growth_complex','Concise.TransverseLab.Three.collision'],
        'independence':joint('sgl_failure'),
        'pattern':grid('test'),
        'sides':grid('sides','obstruction'),
        'fieldtest':grid('sound','complete','ground','image_iff'),
        'repeat':joint('raw_three_at'),
        'gap':joint('raw_distinct','raw_separation'),
        'geometrynew':joint('hg_from_return'),
        'readscale':joint('hg_invariance'),
        'localtest':joint('idc_event'),
        'cut':joint('idc_cut','idc_links'),
        'minimal':joint('idc_image','idc_iteration','idc_read','idc_minimal'),
        'comparison':joint('idc_chart','idc_unique'),
        'actual':joint('idc_actual','idc_again'),
        'universal':joint('idc_return','idc_universal'),
        'strict':joint('idc_nested','idc_strict'),
        'folded':joint('idc_recorded_gap'),
        'marks':joint('cor_seed'),
        'extension':joint('cor_adjoin','cor_invert'),
        'scalar':joint('cor_unique'),
        'first':joint('cor_from_return','cor_two_inputs'),
        'coordinates':joint('cor_cp_point','cor_cp_fixed'),
        'axes':joint('cor_axes_two','cor_axes_graph'),
        'orientations':joint('cor_exact'),
        'intersection':joint('ix_start','ix_law','ix_radial','ix_again'),
        'induced':joint('ix_return'),
        'common':joint('cor_return'),
        'exterior':joint('Exterior.exterior_from_return'),
        'axisfree':joint('pure_frame','pure_law_iff','pure_axis_iff'),
        'signed':joint('pure_act_agrees','pure_act_formula','pure_act_partner_formula','pure_exact'),
        'names':joint('pure_solution','pure_marked'),
        'closure':joint('pure_return'),
        'pair':joint('pure_pair','pure_carry'),
        'both':joint('pure_common'),
        'reverse':joint('pure_pointed_iff','pure_iff'),
        'strength':joint('pure_strength','pure_self_iff'),
        'chains':joint('pure_register','pure_chain_return','pure_internal','pure_self'),
        'inheritedpure':re.findall(r'\x60([\w.]+)',next(l for l in earlier.splitlines() if 'let sg_inheritedpure ←' in l)),
        'priorforms':re.findall(r'\x60([\w.]+)',next(l for l in earlier.splitlines() if 'let sg_priorforms ←' in l)),
        'priorsquares':re.findall(r'\x60([\w.]+)',next(l for l in earlier.splitlines() if 'let sg_newproofs ←' in l)),
        'neutral':joint('mg_center','mg_opposite','mg_other'),
        'scalarunit':joint('mg_sides_spine','mg_cases'),
        'operators':joint('mg_central_norm_iff','mg_central_preserves','mg_central_counterexample','mg_mirror_phase'),
        'centerlaw':joint('mg_center_classify','mg_center_square','mg_center_unique'),
        'opposite':joint('mg_negative','mg_other_eq','mg_distinct','mg_again','mg_involutive','mg_symmetries'),
        'twotables':joint('mg_dual_return','mg_exact'),
        'normalized':joint('mg_domain','mg_projection_identity','mg_star_read','mg_rescaling'),
        'shell':joint('mg_cone_affine','mg_cone_witness','mg_cone_exterior','mg_inside','mg_ball','mg_sphere'),
        'lines':joint('UnitExterior.exterior_from_return'),
        'intrinsic':joint('mg_from_input'),
        'squares':['Concise.ContactInput.squares'],
        'operations':joint('ls_mul','ls_star','ls_inverse','ls_increment','ls_add','ls_sub'),
        'partial':joint('ls_partial_iff','ls_joint'),
        'partialtest':joint('ls_partial_iff'),
        'relay':joint('wt_forward_return','wt_forward_iff'),
        'calibrate':joint('ls_period_iff','ls_period_rows'),
        'repeatrow':joint('ls_every','ls_repeat_all'),
        'propagate':joint('ls_universal'),
        'oldnew':joint('ls_fixed','ls_equivalent','ls_pointed','ls_back'),
        'rawops':joint('ls_add_intrinsic','ls_product','ls_sum','ls_difference','ls_reversals','ls_chart'),
        'quarter':joint('ls_quarter','ls_half_turn'),
        'returnnew':joint('ls_solution','ls_register','ls_strength','ls_duality'),
        'synthesis':joint('ls_recovery'),
        'squaresexists':joint('ls_exists'),
        'squaresfails':joint('ls_failure'),
        'phase':['Concise.ContactInput.phase'],
        'path':joint('op_mate','op_replace','op_from_read'),
        'phasetest':joint('op_exact','op_independent'),
        'columns':joint('pt_column_iff','pt_evaluation_iff'),
        'aliases':joint('pt_obstruction'),
        'incoming':joint('pt_incoming','pt_marked_grid'),
        'observed':joint('pt_readback'),
        'gridfixed':joint('op_fixed','op_build'),
        'phaseequiv':joint('op_prior','op_equivalent','op_solution'),
        'onephase':joint('op_recovery','op_fold','op_strength','op_register'),
        'phaseexists':joint('op_exists'),
        'phasefails':joint('op_failure'),
        'globalrecord':joint('op_recorded','op_historical'),
        'newproofs':core,
        'alllocal':list(all_names),
    }
    selected['pure']=core+selected['priorsquares']+selected['priorforms']+selected['inheritedpure']+sum([selected[k] for k in
        ('literal','basis','motion','metric','radial','turn','frame','equivalence',
         'central','cell','arithmetic','first','pattern')],[])
    return selected

def checked_input():
    for name,expected in {
        'replay-input.txt':'743671c0fc1f387968ee9c6da0444f357494e82d4997159dcb584685f6a2197c',
        'audit.json.gz':'b9e5583bfe418879f5160e424a96b54d3a8cf8ccef0e4c06006652f496df5666',
    }.items():
        require(sha(BASE/name)==expected,'Predecessor changed '+name)
    t=(BASE/'replay-input.txt').read_text()
    roots=declarations()
    def lean_list(ns):
        return '['+', '.join(chr(96)+n for n in ns)+']'
    src=''.join('import '+m+'\n' for m in modules()) + t[:t.index('#print axioms ')]
    src+=''.join('#print axioms '+n+'\n' for n in roots)
    header=t[t.index('/-! Construct a new'):t.index('  let (input, _) ← collectChecked env')]
    prefix='private def directRoot := '+chr(96)+NS
    require(header.count(prefix+'ls_recovery')==1,'Expected negative control')
    src+=header.replace(prefix+'ls_recovery',prefix+'op_recovery')
    inherited=t[t.index('  let (input, _) ← collectChecked env'):].splitlines()[0].split(' env (')[1].split(') blocked')[0]
    src+='  let (input, _) ← collectChecked env ('+inherited+' ++ '+lean_list(roots)+') blocked false\n'
    abstract=scopes()['newproofs']+scopes()['priorsquares']+scopes()['priorforms']+scopes()['first']+scopes()['inheritedpure']
    for key in ('literal','basis','motion','metric','radial','turn','frame','equivalence','central',
                'cell','arithmetic','solution','recovery','recording','geometry','geometrynew','readscale',
                'sides','repeat','pattern','localtest','cut','minimal','actual'):
        abstract+=scopes()[key]
    src+='  let (direct, _) ← collectChecked env '+lean_list(abstract)+' blocked true\n'
    src+=t[t.index('  let proofNames := input.toList'):t.index('  let sg_literal ← collectScope')]
    for key,ns in scopes().items():
        require(all(n in roots or ('`'+n) in t for n in ns),'Bad scope '+key)
        src+='  let sg_'+key+' ← collectScope input '+lean_list(ns)+'\n'
    src+=t[t.index('  let allProofs := proofNames.length'):t.index('  let report := Json.mkObj')]
    src+='\n  let report := Json.mkObj [("entries",Json.arr entries),("members",named pairs),\n'
    src+='    ("generated",named generated),("trust",toJson checked.header.trustLevel.toNat),("direct",named direct.keys),\n'
    src+=',\n'.join('    ("'+key+'",named sg_'+key+'.keys)' for key in scopes())
    return src+']\n  IO.println ("CONTACTS " ++ report.compress)\n'

def build(work):
    for p in ('lean.sh','lean_path.txt','forbidden.txt'):
        shutil.copyfile(ROOT/p,work/p)
    todo=modules()
    def compile_source(m,p):
        print('Building',m,flush=True)
        shutil.copyfile(p,work/p.name)
        r=subprocess.run(['sh','lean.sh','-s','131072','-o',m+'.olean',p.name],
            cwd=work,text=True,capture_output=True)
        require(r.returncode==0 and 'depends on axioms:' not in r.stdout, r.stdout+r.stderr)
    with ThreadPoolExecutor(max_workers=3) as workers:
        active={}
        while todo or active:
            unmet=set(todo)|set(active.values())
            for m,p in list(todo.items()):
                if not set(re.findall(r'^import (\w+)',p.read_text(),re.M)).intersection(unmet):
                    active[workers.submit(compile_source,m,p)]=m
                    del todo[m]
            require(active,'Import cycle')
            for future in wait(active,return_when=FIRST_COMPLETED).done:
                active.pop(future)
                future.result()

def run(work,save):
    src=checked_input()
    print('Replaying',len(declarations()),'local names and the prior tower',flush=True)
    p=subprocess.run(['sh','lean.sh','-s','131072','--stdin'],input=src,cwd=work,text=True,capture_output=True)
    lines=p.stdout.splitlines()
    if p.returncode!=0 or not lines or not lines[-1].startswith('CONTACTS '):
        print(p.stderr[:3500])
        print('\n'.join(x[:410] for x in lines if 'does not depend on' not in x)[:4800])
        raise ValueError('Lean replay failed')
    data=json.loads(lines.pop().split(' ',1)[1])
    log='\n'.join(lines)+'\n'
    print(log.splitlines()[-2:],len(data['entries']),len(data['generated']),flush=True)
    if save:
        (ROOT/'replay-input.txt').write_text(src)
        (ROOT/'replay.log').write_text(log)
        (ROOT/'audit.json.gz').write_bytes(gzip.compress(json.dumps(data,sort_keys=True,ensure_ascii=False,separators=(',',':')).encode(),mtime=0))
    else:
        require(src==(ROOT/'replay-input.txt').read_text(),'Changed input')
        require(log==(ROOT/'replay.log').read_text(),'Changed log')
        require(data==json.load(gzip.open(ROOT/'audit.json.gz')),'Changed graph')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true')
    parser.add_argument('--built',action='store_true',help='Use existing local objects instead of rebuilding')
    args=parser.parse_args()
    if args.built:
        run(ROOT,args.save)
    else:
        with tempfile.TemporaryDirectory() as temp:
            build(Path(temp))
            run(Path(temp),args.save)
