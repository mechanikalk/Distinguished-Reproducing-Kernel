"""Extract the outer telescope of every theorem from the independently replayed environment."""
from replay import ROOT, require, NS
from isolated import scripts
import gzip, json, os, shutil, subprocess, tempfile, argparse
from pathlib import Path
import sys
GUARD = [sys.executable, "-B", str(Path(__file__).resolve().parent / "lean_guard.py")]

def program():
    _,s=scripts()
    return s[:s.index('  let mut entries := #[]')]+'''  let mut records := #[]
  for n in proofNames.toArray.qsort Name.lt do
    let some (.thmInfo h) := checked.checked.get.find? n | throwError "Expected theorem"
    let mut ctx : LocalContext := {}
    let mut target := h.type
    let mut args := #[]
    while target.isForall do
      let ty := target.bindingDomain!
      let nm := target.bindingName!
      let .ok sort := Kernel.check checked ctx ty
        | throwError s!"Kernel could not type the binder {nm} of {n}"
      let .ok p := Kernel.isDefEq checked ctx sort (mkSort .zero)
        | throwError s!"Kernel could not check the sort of {nm} in {n}"
      let head := match ty.getAppFn.constName? with
        | some c => c.toString
        | none => if ty.isForall then "forall" else if ty.isSort then "sort" else "other"
      args := args.push (Json.arr #[toJson nm.eraseMacroScopes.toString, toJson p,
        toJson head, named ty.getUsedConstantsAsSet.toList])
      let id : FVarId := ⟨.num n args.size⟩
      ctx := ctx.mkLocalDecl id nm ty target.binderInfo
      target := target.bindingBody!.instantiate1 (mkFVar id)
    records := records.push (Json.arr #[toJson n.toString, Json.arr args, named target.getUsedConstantsAsSet.toList])
  let result := Json.arr records
  IO.FS.writeFile "binders.json" result.compress
  IO.println s!"Classified {proofNames.length} theorem telescopes after independent replay"
'''

def check(rows):
    graph=json.load(gzip.open(ROOT/'audit.json.gz'))
    theorem={n:(m,typ,set(ds)) for n,m,k,typ,ds in graph['entries'] if k=='theorem'}
    require(len(rows)==len(theorem) and {r[0] for r in rows}==set(theorem),'Incomplete telescope coverage')
    keyed={n:args for n,args,_ in rows}
    for n,expected in {
        'pg_models':[],
        'pg_endpoint':[NS+'rw_marked','Concise.ContactInput.readings',
            'Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum',NS+'cq_cube',NS+'trq_close'],
        **{n:[NS+'rw_marked','Concise.ContactInput.readings',
            'Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum',NS+'trq_close']
            for n in ('pg_regular','pg_endpoints')},
        'trq_return':['Concise.ContactInput.edgeReturn'],
        'trq_examples':[], 'tmh_pair':[],
        **{n:[NS+'rw_marked','Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum']
            for n in ('trq_sup_iff','trq_approach_iff','trq_fine_iff','trq_thin_iff')},
        **{n:[NS+'rw_marked','Concise.ContactInput.readings','Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum']
            for n in ('trq_columns','trq_close_marks','trq_build')},
        'cq_return':['Concise.ContactInput.edgeReturn'],
        **{n:[] for n in ('cq_gap','cq_attained','ce_iff','ce_rows','ce_record','ce_literal','ce_previous')},
        'ce_restore':[NS+'ce_raw'], 'ce_reduce':[NS+'il_raw'],
        'cq_lub_iff':[NS+'rw_marked',NS+'ro_positive'], 'cq_transfer':[NS+'rw_marked',NS+'pz_real'],
        'cq_column':[NS+'rw_marked','Concise.ContactInput.readings',NS+'ro_positive'],
        'cq_exclude':[NS+'rw_marked','Not'], 'cq_binary':[NS+'rw_marked',NS+'cq_complete'],
        **{n:['Concise.ContactInput.rows'] for n in ('ro_from_rows','ri_from_rows',
            'rc_from_rows','rpow_from_rows','rpow_readings','rball_from_rows','rbit_from_rows',
            'rnum_from_rows','rgc_from_rows','rret_from_rows','rord_return',
            'rd_from_rows','rpb_from_rows','rmv_from_rows','rax_raw','rax_rigidity',
            'rax_selection','rax_joint','rax_return','rax_readings',
            'ta_from_rows','td_readback','td_from_rows','tc_from_rows','tg_exact','tg_grow',
            'tl_decode','tl_repeat','tl_whole','tl_compute','tl_return','ty_from_rows','tn_from_rows','pz_from_rows','pz_return')},
        **{n:['Concise.ContactInput.transverse'] for n in ('ixc_frame','ixc_select','ixc_operators','ixc_rows','ixc_return')},
        **{n:[] for n in ('il_counter','ixc_pointed','ixc_iff','ixc_previous','ixc_record','ixc_solution','ixc_failure','ixc_examples')},
        'ixc_restore':[NS+'dc_marked'], 'dc_normalize':[NS+'dc_raw'], 'il_turn':[NS+'il_raw'],
        'un_rows':['Concise.ContactInput.unscaled'], 'un_iff':[],
        'un_select':[NS+'un_marked'], 'un_free':[NS+'rw_marked'],
        'un_examples':[], 'un_marks':['Concise.ContactInput.unscaled'],
        'un_recognize':['Concise.ContactInput.unscaled'], 'un_solution':[],
        'un_unique':[NS+'rax_solution',NS+'rax_solution'], 'un_support':[],
        'un_return':['Concise.ContactInput.unscaled'],
        'pz_witness':[], 'pz_real_gap':[], 'pz_phase':[NS+'rw_marked'], 'pz_section':[NS+'rw_marked'],
        'pz_compare':[NS+'rw_marked','Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum',NS+'am_mul',NS+'pz_real'],
        **{n:[NS+'rw_marked','Concise.ContactInput.readings'] for n in
            ('pz_totals','pz_single','pz_stable','pz_column','pz_partner_column')},
        'tx_pair':[], 'ty_gap':[], 'ty_independent':[], 'tn_obstruction':[], 'tn_coexist':[],
        'tn_transfer':[NS+'rw_marked',NS+'tn_compare'], 'tn_build':[NS+'rw_marked'],
        'tl_previous':[NS+'rw_marked'], 'tn_real':[NS+'rw_marked','Concise.NativeIncidenceDiagram.LocalBook.SameRow'],
        'rax_model':[], 'rax_strength':[], 'rax_recover':[], 'rax_solution_iff':[],
        'rax_input':[], 'rax_literal':[NS+'rw_marked'], 'rax_cells':[NS+'rax_solution'],
        'rord_exists':[], 'rbit_limit':[NS+'au_solution'],
        'rmark_unit':[NS+'au_solution'], 'roc_live':[NS+'rw_marked',NS+'rc_count',
            'Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum'],
        'ah_arithmetic':['Concise.ContactInput.rows'], 'ah_geometry':['Concise.ContactInput.rows'],
        'au_return':['Concise.ContactInput.rows'], 'an_from_rows':['Concise.ContactInput.rows'],
        'ac_from_rows':['Concise.ContactInput.rows'], 'au_iff':[], 'au_criterion':[],
        'au_exists':[], 'au_alias':[], 'au_recorded':[], 'au_failure':[],
        'rw_motion':['Concise.ContactInput.rows'],
        'rw_calibrated':[NS+'sgl_frame','Concise.ContactInput.rows'],
        'op_recovery':['Concise.ContactInput.phase'],
        'rw_recovery':[], 'rw_recorded':[], 'rw_exists':[], 'rw_answer_iff':[],
        'rw_alias':[], 'rw_failure':[], 'rw_read':[NS+'rw_solution']
    }.items():
        require([h for _,p,h,_ in keyed[NS+n] if p]==expected,'Premise mismatch '+n)
    out=['name\tmodule\touter_parameters\tproposition_valued_premises\tpremise_heads\tstatement']
    for n,args,target in rows:
        m,typ,ds=theorem[n]
        require(set(target).union(*(set(a[3]) for a in args))<=ds,'Type references outside full closure '+n)
        ps=[h for name,p,h,c in args if p]
        out.append('\t'.join((n,m,str(len(args)),str(len(ps)),','.join(ps),' '.join(typ.split()))))
    return '\n'.join(out)+'\n'

def run(lean,save):
    env={k:v for k,v in os.environ.items() if k not in
          ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_PLUGIN_PATH','LEAN_PACKAGE_NAME')}
    pref=subprocess.check_output(GUARD+[lean,'--print-prefix'],env=env,text=True).strip()
    lean=str(Path(pref)/'bin'/'lean')
    with tempfile.TemporaryDirectory() as t:
        require(subprocess.check_output(GUARD+[lean,'--version'],cwd=t,env=env,text=True)==(ROOT/'compiler.txt').read_text(),'Compiler mismatch')
        with gzip.open(ROOT/'kernel-terms.gz') as src, (Path(t)/'proofs').open('wb') as dst:
            shutil.copyfileobj(src,dst)
        p=subprocess.run(GUARD+[lean,'-DwarningAsError=true','-s','131072','--stdin'],env=env,cwd=t,text=True,
                         input=program(),capture_output=True)
        print(p.stdout[:2000],flush=True)
        require(p.returncode==0 and not p.stderr,p.stderr[:1500] or 'Binder inspection failed')
        raw=(Path(t)/'binders.json').read_bytes()
        out=check(json.loads(raw))
        if save:
            (ROOT/'binders.json.gz').write_bytes(gzip.compress(raw,mtime=0))
            (ROOT/'premises.tsv').write_text(out)
            (ROOT/'premise-check.txt').write_text(program())
        else:
            require(json.loads(raw)==json.load(gzip.open(ROOT/'binders.json.gz')) and
                    out==(ROOT/'premises.tsv').read_text() and program()==(ROOT/'premise-check.txt').read_text(),'Changed premises')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--save',action='store_true')
    args=parser.parse_args()
    run(args.lean,args.save)
