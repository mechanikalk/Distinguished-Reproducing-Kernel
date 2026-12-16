"""Regression tests for the archival path audit. No compiler or subprocess."""
import unittest
from audit import atom, ledger, routes, PREFIX

class PathChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.db, cls.args = ledger()
        rows, steps = routes(cls.db,cls.args)
        cls.paths={(a,b):p for a,b,_,p in rows[1:]}
        cls.steps={(a,b,n.split('.')[-1],d) for a,b,_,n,d in steps[1:]}

    def test_separate_names(self):
        self.assertIn(('ContactInput.datum','ReturnInput.datum','sgl_previous','mp'),self.steps)
        self.assertEqual(self.paths['ContactInput.datum','rows'],'op_prior.mpr rw_joint.mp.1')
        self.assertNotIn(('rows','ContactInput.datum'),self.paths)
        self.assertNotIn(('rows','∃ rf_solution'),self.paths)

    def test_projection_and_marks(self):
        self.assertIn(('phase','rows','rw_joint','mp.1'),self.steps)
        self.assertIn(('phase','∃ sgl_frame','rw_joint','mp.2'),self.steps)
        self.assertNotIn(('rows','phase'),self.paths)
        self.assertIn(('rows','∃ rax_solution'),self.paths)
        self.assertNotIn(('rows','rax_solution'),self.paths)

    def test_qualifications(self):
        a='Concise.ContactInput.rows'
        for text in ['¬ '+a+' Q',a+' R',a+' Q → False','∃ a, '+a+' Q',
                     '∃ x y, '+a+' Q y x',a+' Q ∨ False','∃ Q, '+a+' Q Q']:
            self.assertIsNone(atom(text,self.db),text)

    def test_no_lost_conditions(self):
        a='Concise.ContactInput.rows Q'
        b='Concise.ContactInput.datum Q'
        for i,text in enumerate([a+' ↔ '+b+' ∨ False',a+' → True → '+b,
                                 a+' ↔ ¬ '+b, a+' → '+b+' ∧ True → False',
                                 '(∃ x, '+a+') → '+b,a+' → '+b.replace(' Q',' R')]):
            self.db['test']=('Test','theorem',PREFIX+text,[])
            try:
                _,steps=routes(self.db,{**self.args,'test':([],[])})
                self.assertFalse(any(row[3]=='test' for row in steps), (i,text))
            finally:
                del self.db['test']

    def test_recorded_inputs(self):
        def heads(alias):
            [(args,_)]=[v for n,v in self.args.items() if n.endswith('.'+alias)]
            return [h.split('.')[-1] for x,b,h,t in args if b]
        for n in ['an_from_rows','rd_from_rows','ah_arithmetic','ah_geometry']:
            self.assertEqual(heads(n),['rows'])
        for n in ['ent_exists','sgl_exists','rax_model','cl_real','cl_skew']:
            self.assertEqual(heads(n),[])

if __name__=='__main__':
    unittest.main()
