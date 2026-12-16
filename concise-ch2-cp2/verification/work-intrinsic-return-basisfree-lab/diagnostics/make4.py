from files import *
act="""
/-- With the same incidence and unit, every exact action yields the
    same two readings. The witnesses of the action need not be unique. -/
theorem pure_act_agrees (s : Start Q e f o) (g : rf_exact Q A) :
    Agree (rf_value Q A e) (rf_value Q (Deflect Q e) e) ∧
    Agree (rf_partner Q A e) (rf_partner Q (Deflect Q e) e) := by
  have p := s.1.spine
  have anc := s.from_contact
  have ab : Abelian Q e f := cx_ab s
  have r := rf_rule_of p anc ab g
  have values : Agree (rf_value Q A e) (rf_value Q (Deflect Q e) e) := by
    intro x y z
    obtain ⟨v,_,val,uniq⟩ := pure_act_value s x y
    obtain ⟨_,_,_,xy,plus,aa,ac⟩ := (pure_act_formula s).mp val
    have a : rf_value Q A e x y v :=
      pure_act_cube p anc ab r ⟨_,xy,(p.incidence.projective_plus p.moves _ _ _).mpr plus⟩ aa ac
    have m := pure_act_pull p anc ab r x y
    obtain ⟨_,_,_,u⟩ := ev_uniform p ab m
    constructor
    · intro h
      have eq := (u _ ((rf_unit p anc ab m).mp h)).trans (u _ ((rf_unit p anc ab m).mp a)).symm
      subst z
      exact @val
    intro h
    have eq := uniq _ h
    subst z
    exact @a
  refine ⟨values,?_⟩
  intro x y z
  apply exists_congr
  intro t
  have cycle := (rf_cycle_iff p anc r (x:=x) (t:=t)).trans
    (rf_cycle_iff p anc (rf_example p anc)).symm
  obtain ⟨c,_,val,_⟩ := pure_act_value s t y
  have m := pure_act_pull p anc ab r t y
  have measure := (rf_unit p anc ab m).mp ((values t y c).mpr val)
  have inv := (rf_inverse_iff p anc ab m (z:=z)).trans
    ((ev_undo_iff p ab m measure).trans (pure_act_inverse s val).symm)
  exact ⟨fun h => ⟨cycle.mp h.1,inv.mp h.2⟩,fun h => ⟨cycle.mpr h.1,inv.mpr h.2⟩⟩
"""
save('ReturnPureActionForced','ReturnPureActionPartner',act)
audit('ReturnPureActionForced')
