"""Index the separate restart proofs. Only a matching replay can mark them checked."""
import csv
import re
import sys

from combined import HERE, NS, SIGNED, INPUT, ledger, reconcile, require, source_check, verify_bridge

# Each entry lists a few direct mathematical suppliers to cross-check. The
# checked mode also walks all kernel dependencies, including implicit ones.
SUPPLIERS = {
    'slice_truth': 'hs_exact_exchange_datum hs_focus_join rw_line hs_exact_slice_iff',
    'slice_possible': 'hs_exact_slice_truth hs_exact_slice_local hs_exact_local_possible',
    'slice_inclusion': 'hs_exact_local_iff',
    'profile_arrow': 'hs_exact_profile',
    'product_arrow': 'hs_exact_bit_names hs_exact_bit_operations rbit_agree',
    'sentence': 'pure_record_read hs_exact_readback hs_exact_register hs_exact_slice_truth hs_exact_product_arrow',
    'scale_relation': 'au_criterion am_one_right hs_shift_move ac_recip_total ac_shift_zero am_zero',
    'restart': 'hs_exact_units hs_input_faces au_links hs_exact_repeat hs_exact_criterion hs_exact_decode',
    'geometry_entry': 'hs_constructed_record pure_record_read ClaudeModel.row_inj',
    'any_stage': 'pure_chain_read hs_exact_register hs_exact_admission_point',
    'sentence_model': 'hs_exact_geometry_entry hs_exact_criterion hs_exact_separate',
    'restart_limit': 'au_alias sgl_solution hs_exact_criterion hs_exact_repeat',
    'scale_zero': 'am_congr ac_shift_unique hs_exact_name rw_exact',
    'scale_back': 'am_total am_move am_cancel am_one_live',
    'scale_column': 'au_criterion ap_scalar ap_unique hs_shift_move az_diff_axis',
    'scale_cancel': 'ac_shift_total hs_exact_scale_back ac_shift_zero',
    'scale_inverse': 'hs_exact_scale_zero hs_exact_scale_cancel hs_div_total hs_div_exact aq_comm',
    'scale_frame': 'hs_rebuild_fixed hs_face_at hs_standard_marks hs_standard_output rw_across rax_cells',
    'scale_test': 'hs_exact_scale_frame hs_exact_scale_back hs_exact_name',
    'scale_datum': 'hs_exact_fixed_table hs_exact_scale_test hs_exact_row_names',
    'scale_record': 'hs_exact_scale_test hs_exact_restart hs_exact_register hs_exact_readback pure_record_read',
    'scale_model': 'hs_exact_geometry_entry hs_exact_criterion hs_exact_scale_datum',
}
PROPS = {
    'slice_truth': ['hs_exact_exchange'], 'slice_possible': ['hs_exact_exchange'],
    'slice_inclusion': ['hs_exact_exchange'], 'profile_arrow': ['rax_solution'],
    'product_arrow': ['rax_solution','DistinctAxis','Origin','ReadsBit','ReadsBit'],
    'scale_relation': ['rax_solution'], 'restart': ['rax_solution','DistinctAxis'],
    'any_stage': ['pure_chain'],
    'scale_zero': ['rw_marked'], 'scale_back': ['rw_marked','Exists'],
    'scale_column': ['rax_solution'], 'scale_cancel': ['rw_marked','Aligned'],
    'scale_inverse': ['rw_marked'],
    'scale_frame': ['Equivalent','ConstantRow','forall'],
    'scale_test': ['Equivalent','ConstantRow','forall'],
}
PREFIX = NS+'hs_exact_'

def sources():
    files = {p.stem for p in (SIGNED/'next').glob('*.lean')}
    require(files==set(verify_bridge.NEXT),'unmapped restart module')
    return {n:(SIGNED/'next'/(n+'.lean')).read_text() for n in verify_bridge.NEXT}

def index(files, roots, providers):
    inventory = source_check.inventory(files)
    entries = list(csv.DictReader(inventory.splitlines(),delimiter='\t'))
    names = [PREFIX+s for s in SUPPLIERS]
    require([e['name'] for e in entries]==names and all(e['kind']=='theorem' for e in entries),
            'unexpected sentence declaration')
    require([n for n in roots if providers.get(n) in files]==names and
            all(providers.get(e['name'])==e['module'] for e in entries),'unmapped sentence proof')
    blocks = [b for source in files.values() for b in
              re.split(r'^theorem hs_exact_\w+\b',source.split('#print axioms')[0],flags=re.M)[1:]]
    require(len(blocks)==len(entries),'sentence proof count')
    for suffix,block in zip(SUPPLIERS,blocks):
        for supplier in SUPPLIERS[suffix].split():
            require(re.search(r'\b'+re.escape(supplier)+r'\b',block),'missing source reference '+supplier)
    return entries

def additions(old, current, entries, groups, args):
    """Compare every old replay edge and classified binder, then index the difference."""
    def edges(result):
        return {n:(k,sorted(deps)) for n,k,deps in result[-2]}
    prior, fresh = edges(old), edges(current)
    require(all(fresh.get(n)==v for n,v in prior.items()),'changed prior proof dependency')
    binders = {n:(k,a) for n,k,a in current[-1]}
    require(all(binders.get(n)==(k,a) for n,k,a in old[-1]),'changed prior binder')
    search = verify_bridge.replay_inputs
    extra = {n:(m,line,kind) for n,(m,line,kind,_) in search.material(extended=True)[1].items()
             if m in search.EXTENSIONS}
    require(len(extra)==50 and sum(k=='theorem' for _,_,k in extra.values())==40,
            'arithmetic extension count')
    extra.update({e['name']:(e['module'],int(e['line']),e['kind']) for e in entries})
    delta = fresh.keys()-prior.keys()
    require(set(extra)==delta & groups.keys(),'missing or unexpected additions')
    require(current[0]-old[0]==len(delta) and current[2]-old[2]==len(delta & args.keys()),
            'wrong extension size')
    require([b[2] for b in args[NS+'sr_recovery_datum'] if b[1]]==[INPUT+'datum']
            and NS+'sgl_exists' not in groups[NS+'sr_recovery_datum']
            and not args[NS+'sr_recovery_model']
            and {NS+'sr_recovery_datum',NS+'sgl_exists'} <= groups[NS+'sr_recovery_model'],
            'arithmetic recovery provenance')
    sc = 'Concise.ConstructiveScope.'
    for name in ('scFin_complete','scFin_derivation'):
        require(sc+'scFin_Wide' in [b[2] for b in args[sc+name] if b[1]],
                'missing restricted formula class '+name)
    out = [('name','kind','module','line','outer_binders','prop_binders','proposition_heads',
            'new_direct_dependencies')]
    for n in sorted(delta):
        kind,deps = fresh[n]
        module,line,source_kind = extra.get(n,('generated','-',kind))
        require(kind==('definition' if source_kind=='def' else source_kind),'wrong kind '+n)
        outer=number=heads='-'
        if n in args:
            props=[b[2].split('.')[-1] for b in args[n] if b[1]]
            outer,number,heads=len(args[n]),len(props),','.join(props) or '-'
        out.append((n,kind,module,line,outer,number,heads,','.join(d for d in deps if d in delta) or '-'))
    return out

def rows():
    _,roots,providers,_ = verify_bridge.assemble(sentence=True)
    entries = index(sources(),roots,providers)
    db,types = ledger()
    base = verify_bridge.main([])
    result = verify_bridge.main(['--sentence'])
    groups,args,totals = reconcile(db,types,result,sentence=True)
    extension = additions(base,result,entries,groups,args)
    search = set(verify_bridge.replay_inputs.material(extended=True)[1])
    out = [('module','line','theorem','standalone','proposition_inputs','closure','source_references')]
    for entry,suffix in zip(entries,SUPPLIERS):
        n = entry['name']
        refs = {('Concise.' if '.' in s else NS)+s for s in SUPPLIERS[suffix].split()}
        nodes = groups[n]
        require(refs <= nodes and not nodes.intersection(search),'restart dependencies '+n)
        require((NS+'sgl_exists' in nodes)==(suffix=='restart_limit'),'existence dependency '+n)
        if suffix=='geometry_entry':
            require(not nodes.intersection({INPUT+'datum',NS+'hs_exact_criterion'}),'circular geometry input')
        if suffix in ('scale_relation','scale_zero','scale_back','scale_column','scale_cancel',
                      'scale_inverse','scale_frame','scale_test'):
            require(not nodes.intersection({INPUT+'datum',NS+'cs_step',NS+'hs_exact_criterion'}),
                    'scale derivation used the final datum '+n)
        if suffix in ('geometry_entry','sentence_model','restart_limit','scale_model'):
            require(not args[n],'unexpected parameter '+n)
        inputs = [b[2].split('.')[-1] for b in args[n] if b[1]]
        require(inputs==PROPS.get(suffix,[]),'unexpected propositions '+n)
        out.append((entry['module'],entry['line'],n.split('.')[-1],'checked',
                    ','.join(inputs) or '-',len(nodes),SUPPLIERS[suffix]))
    return [('sentence.tsv',out),('extensions.tsv',extension),('expanded-totals.tsv',totals)]

if __name__=='__main__':
    require(sys.argv[1:] in ([],['--refresh']),'only --refresh is supported')
    for name,data in rows():
        report = HERE/name
        text = ''.join('\t'.join(map(str,row))+'\n' for row in data)
        if '--refresh' in sys.argv:
            report.write_text(text)
        require(report.read_text()==text,'stale '+name)
        print(name,len(data)-1,'rows checked.')
