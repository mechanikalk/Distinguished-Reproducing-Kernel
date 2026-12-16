from files import *
act='''
/-- The compact response is the sum of the unit and the recovered pairing. -/
def pure_act_form (Q : X → X → Prop) (e x y z : X) :=
  ∃ a, Projective.pairing Q e x y a ∧ Projective.plus Q e e a z

theorem pure_act_form_value (p : Spine Q e f o) (x y : X) :
    ∃ a, pure_act_form Q e x y a := by
  obtain ⟨_,r,i,_⟩ := pair_value p x y
  obtain ⟨_,j⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) r
  exact ⟨_,_,i,(p.incidence.projective_plus p.moves _ _ _).mpr j⟩

'''
act+=(rf('rf_factor')+rf('rf_readout')).replace('rf_factor','pure_act_factor').replace('rf_readout','pure_act_readout').replace('Projective.form Q e true','pure_act_form Q e').replace('⟨_,_,form,_⟩ := form_value p true','⟨_,form⟩ := pure_act_form_value p')
act+='''
theorem pure_act_contact_level (p : Spine Q e f o) (anc : Anchor Q e)
    (h : pure_act_form Q e x y a) : Q x y ↔ a = o := by
  obtain ⟨_,j,u⟩ := h
  have s := (p.incidence.projective_plus p.moves _ _ _).mp u
  refine (pair_hit p j).trans ((anchor_edge p.incidence p.moves anc j.1).trans ?_)
  exact ⟨fun ⟨_,g,k⟩ => (p.incidence.single p.moves s k).trans (p.pin g),
    fun eq => ⟨o,p.origin,eq ▸ s⟩⟩

'''
act+=rf('rf_contact').replace('rf_contact','pure_contact').replace('contact_level','pure_act_contact_level').replace('rf_readout','pure_act_readout')
act+='''
theorem pure_exact (s : Start Q e f o) : rf_exact Q (Deflect Q e) := by
  have p := s.1.spine
  have r := rf_example p s.from_contact
  exact ⟨r.1,r.2.2,fun _ _ => (pure_contact p s.from_contact (cx_ab s) r).mp⟩

'''
act+=rf('rf_flip').replace('rf_flip (g : ev_input Q e o)','pure_flip (s : Start Q e f o)').replace('  obtain ⟨_,st⟩ := ev_forward g\n','').replace('st.','s.').replace('(rf_conditions g).mp r','rf_rule_of p s.from_contact (cx_ab s) r')
save('ReturnPureAction','ReturnCorDatum',act.replace('\n\n\n','\n\n'))
audit('ReturnPureAction')
