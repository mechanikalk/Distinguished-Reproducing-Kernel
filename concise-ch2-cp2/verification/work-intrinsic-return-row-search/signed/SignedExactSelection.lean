import SignedExactBridge
import SignedFlipReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- The mark is existential. The two tests on its axis are recovered
    simultaneously. A bare row solution can have duplicate axial names. -/
theorem hs_exact_criterion :
    Concise.ContactInput.datum Q ↔ ∃ e K L, rax_solution Q e K L ∧ DistinctAxis Q e := by
  constructor
  · intro h
    obtain ⟨e,⟨o,f,M,D,P,w⟩,dist⟩ := rw_comparison.mp (op_prior.mpr h)
    obtain ⟨K,L,obs⟩ := rax_exists w
    exact ⟨e,K,L,rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,obs⟩,dist⟩
  rintro ⟨e,K,L,s,dist⟩
  exact op_prior.mp (rw_comparison.mpr ⟨e,(rax_recover.mp s).1,dist⟩)

/-- Recover the original input on both decoded relations, retaining
    the same mark and the same two tables in their original order. -/
theorem hs_exact_decode (s : rax_solution Q e K L) (dist : DistinctAxis Q e) :
    ∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
      rax_solution R e K L ∧ DistinctAxis R e ∧ Concise.ContactInput.datum R := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have p := (an_map w).1
  have fd : DistinctAxis (po_flip Q o) e :=
    fun {_ _} r m => dist ((mi_ray w.1 p).mp r) ((mi_rows w.1 p).mp m)
  have both : DistinctAxis (Links K) e ∧ DistinctAxis (Links L) e := by
    rcases au_pair w k l with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨(po_pin_eq a).mp dist,(po_pin_eq b).mp fd⟩
    exact ⟨(po_pin_eq b).mp fd,(po_pin_eq a).mp dist⟩
  intro R side
  have sol := (hs_input_faces (R := R) s).mpr side
  have pin : DistinctAxis R e :=
    side.elim (fun h => (po_pin_eq h).mpr both.1) (fun h => (po_pin_eq h).mpr both.2)
  exact ⟨sol,pin,hs_exact_criterion.mpr ⟨e,K,L,sol,pin⟩⟩

/-- For arbitrary candidate tables, the intrinsic observation test,
    the pair of formulas and agreement with the solution coincide.
    The exponents can be tested independently on the two faces. -/
theorem hs_exact_equations (s : rax_solution Q e K L) :
    ∃ o b c, Origin Q o ∧ IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      (∀ U V, Concise.ContactInput.observe Q e U V ↔
        (∀ x y z, U x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, V x y z ↔ ac_partner Q e o x y z)) ∧
      (∀ U V, Concise.ContactInput.observe Q e U V ↔
        (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
      (∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        SameRow Q i c ∧ SameRow Q j c) ∧
      (∀ i, rd_height Q e o i ↔ SameRow Q i c) := by
  obtain ⟨⟨o,f,M,D,P,w⟩,obs⟩ := rax_recover.mp s
  obtain ⟨b,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.toProbeSum.total b e
  refine ⟨o,b,c,ra_origin w,ee,be,fun _ _ => (rax_literal w).trans (rax_formula w),?_,?_,
    fun _ => rd_height_iff w ee be⟩
  · intro U V
    refine ⟨fun a => rax_rigid w ((rax_literal w).mp a) obs,?_⟩
    rintro ⟨left,right⟩
    obtain ⟨k,l⟩ := (rax_formula w).mp obs
    exact ((rax_literal w).trans (rax_formula w)).mpr ⟨fun x y z => (left x y z).trans (k x y z),
      fun x y z => (right x y z).trans (l x y z)⟩
  intro i j
  have a := rd_terminal_iff (a := i) w ee be
  have d := rd_terminal_iff (a := j) w ee be
  exact ((rax_literal w).trans (rax_degree w)).trans ⟨fun h => ⟨a.mp h.1,d.mp h.2⟩,fun h => ⟨a.mpr h.1,d.mpr h.2⟩⟩

/-- At every admissible mark the same equation characterizes all
    observations. This permits different names for the unit. -/
theorem hs_exact_every_mark (atMark : rw_at Q e) :
    ∃ o K L, Origin Q o ∧ Concise.ContactInput.observe Q e K L ∧
      (∀ U V, Concise.ContactInput.observe Q e U V ↔
        (∀ x y z, U x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, V x y z ↔ ac_partner Q e o x y z)) ∧
      ∀ U V, Concise.ContactInput.observe Q e U V ↔
        (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z) := by
  obtain ⟨K,L,s⟩ := un_support.mp atMark
  obtain ⟨o,_,_,z,_,_,formula,only,_⟩ := hs_exact_equations s
  have obs := (only K L).mpr ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  exact ⟨o,K,L,z,obs,formula,only⟩

/-- Decoding either table and applying the literal test again
    recovers the same ordered outputs, at every entry. -/
theorem hs_exact_repeat (s : rax_solution Q e K L) :
    ∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
      ∀ U V, Concise.ContactInput.observe R e U V ↔
        (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z) := by
  intro R side
  obtain ⟨_,_,_,_,_,_,_,only,_⟩ := hs_exact_equations ((hs_input_faces s).mpr side)
  exact only

/-- A table that passes the literal test at an admissible mark
    already meets the decoded fixed point condition, and conversely. -/
theorem hs_exact_return_iff :
    rax_solution Q e K L ↔ rw_at Q e ∧ Concise.ContactInput.observe Q e K L := by
  constructor
  · intro h
    obtain ⟨⟨o,f,M,D,P,w⟩,a⟩ := rax_recover.mp h
    exact ⟨⟨o,f,M,D,P,w⟩,(rax_literal w).mpr a⟩
  rintro ⟨⟨o,f,M,D,P,w⟩,a⟩
  exact rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,(rax_literal w).mp a⟩

/-- Reading a constant row of either output recovers the very
    same unit, even when the row containing it is unspecified. -/
theorem hs_exact_units (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    (∀ i, (∃ j, ConstantRow K j i) ↔ i = e) ∧
    (∀ i, (∃ j, ConstantRow L j i) ↔ i = e) := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  constructor
  · intro i
    constructor
    · rintro ⟨j,h⟩
      exact pin (.inl rfl) (ac_compact_unique w ((k j o i).mp (h o))
        (ac_unit w (ap_null w (ra_origin w) j)).1)
    rintro rfl
    exact ⟨o,fun x => (k o x _).mpr (ac_unit w (ap_zero w x)).1⟩
  intro i
  constructor
  · rintro ⟨j,h⟩
    exact pin (.inl rfl) (ac_partner_unique w ((l j o i).mp (h o))
      (ac_unit w (ap_null w (ra_origin w) j)).2)
  rintro rfl
  exact ⟨o,fun x => (l o x _).mpr (ac_unit w (ap_zero w x)).2⟩

/-- Classify all relation and unit presentations of a selected pair.
    The reverse test uses only the decoded contacts and equality of marks. -/
theorem hs_exact_presentations (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ∀ R i, (rw_at R i ∧ Concise.ContactInput.observe R i K L) ↔
      i = e ∧ (Equivalent R (Links K) ∨ Equivalent R (Links L)) := by
  intro R i
  refine hs_exact_return_iff.symm.trans ?_
  constructor
  · intro h
    obtain ⟨p,_,_,_,_,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp h)
    have ie : i = e := ((hs_exact_units s pin).1 i).mp
      ⟨p,fun x => (k p x i).mpr (ac_unit w (ap_zero w x)).1⟩
    subst i
    exact ⟨rfl,(hs_input_faces s).mp h⟩
  rintro ⟨rfl,side⟩
  exact (hs_input_faces s).mpr side

/-- Selection has the named datum as its sole relational input.
    Re-read it on each face and record the return on arbitrary chains. -/
theorem hs_exact_select (h : Concise.ContactInput.datum Q) :
    ∃ e o b c K L, DistinctAxis Q e ∧ rax_solution Q e K L ∧ Concise.ContactInput.observe Q e K L ∧
      Origin Q o ∧ IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      (∀ U V, Concise.ContactInput.observe Q e U V ↔
        (∀ x y z, U x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, V x y z ↔ ac_partner Q e o x y z)) ∧
      (∀ U V, Concise.ContactInput.observe Q e U V ↔
        (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
      (∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        i = c ∧ j = c) ∧
      (∀ i, rd_height Q e o i ↔ i = c) ∧
      (rax_solution (Links K) e K L ∧ rax_solution (Links L) e K L) ∧
      (Concise.ContactInput.datum (Links K) ∧ Concise.ContactInput.datum (Links L)) ∧
      ∀ T, pure_chain K L (Concise.ContactInput.datum Q ∧
        Concise.ContactInput.datum (Links K) ∧ Concise.ContactInput.datum (Links L) ∧
        hs_rectangle Q e ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) ∧
        (∀ Z W, pure_chain K L Z W → (W ↔ Z))) T → T := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,b,c,zero,ee,be,eqs,unique,degree,height⟩ := hs_exact_equations s
  obtain ⟨⟨_,_,_,_,_,w⟩,raw⟩ := rax_recover.mp s
  have obs := (rax_literal w).mpr raw
  have rc := rw_exact pin (an_sum_axis w (an_sum_axis w am_unit am_unit ee) am_unit be)
  have lit (i : X) : SameRow Q i c ↔ i = c := by
    constructor
    · exact fun r => pin rc r
    rintro rfl
    exact am_refl
  have a := hs_exact_decode s pin (Links K) (.inl (fun _ _ => Iff.rfl))
  have d := hs_exact_decode s pin (Links L) (.inr (fun _ _ => Iff.rfl))
  obtain ⟨left,right⟩ := (eqs K L).mp obs
  refine ⟨e,o,b,c,K,L,pin,s,obs,zero,ee,be,eqs,unique,?_,
    fun i => (height i).trans (lit i),⟨a.1,d.1⟩,
    ⟨a.2.2,d.2.2⟩,rax_register _ ?_ X Q e K L s⟩
  · intro i j
    exact (degree i j).trans ⟨fun h => ⟨(lit i).mp h.1,(lit j).mp h.2⟩,
      fun h => ⟨(lit i).mpr h.1,(lit j).mpr h.2⟩⟩
  exact ⟨hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩,a.2.2,d.2.2,(hs_exact_marked_cycle w).1,
    left,right,fun _ _ => au_chain_iff (rax_solution_iff.mp s)⟩

/-- Every entry has exactly one output point. On the reciprocal
    face the zero branch is treated separately, with no division. -/
theorem hs_exact_cells (s : rax_solution Q e K L) (pin : DistinctAxis Q e) (x y : X) :
    (∃ a, K x y a ∧ ∀ t, K x y t → t = a) ∧
    (∃ b, L x y b ∧ ∀ t, L x y t → t = b) := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨⟨a,ha,ua⟩,⟨b,hb,ub⟩⟩ := rax_cells s x y
  have ka : Aligned Q e a := by
    obtain ⟨_,_,_,_,_,m,p⟩ := (k x y a).mp ha
    exact am_closed w p (am_closed w m (ad_axis w m))
  have lb : Aligned Q e b := by
    obtain ⟨_,_,_,_,_,_,recip⟩ := (l x y b).mp hb
    rcases recip with ⟨_,z⟩|m
    · exact am_along (am_null w) (am_rev z)
    exact ad_axis w (am_reverse w m)
  exact ⟨⟨a,ha,fun t ht => pin (rw_exact pin ka) (ua t ht)⟩,
    ⟨b,hb,fun t ht => pin (rw_exact pin lb) (ub t ht)⟩⟩

/-- Existence of a pair selected by the test, with the two input
    relations read from those very tables. No external scalar type. -/
theorem hs_exact_selected_model :
    ∃ (Y : Type) (R : Y → Y → Prop) (e o b c : Y) (K L : Y → Y → Y → Prop),
      Concise.ContactInput.datum R ∧ rax_solution R e K L ∧ DistinctAxis R e ∧
      Origin R o ∧ IntrinsicSum R e e b ∧ IntrinsicSum R b e c ∧
      (∀ i j, Concise.ContactInput.observe R e (rgc_eval R e o i) (rgc_partner R e o j) ↔
        i = c ∧ j = c) ∧
      (∀ i, (∃ j, ConstantRow K j i) ↔ i = e) ∧
      (∀ i, (∃ j, ConstantRow L j i) ↔ i = e) ∧
      (∀ x y, (∃ a, K x y a ∧ ∀ t, K x y t → t = a) ∧
        (∃ a, L x y a ∧ ∀ t, L x y t → t = a)) ∧
      (∀ x y z, K x y z ↔ ac_compact R e o x y z) ∧
      (∀ x y z, L x y z ↔ ac_partner R e o x y z) ∧
      (∀ U V, Concise.ContactInput.observe R e U V ↔
        (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
      (rax_solution (Links K) e K L ∧ rax_solution (Links L) e K L) ∧
      Concise.ContactInput.datum (Links K) ∧ Concise.ContactInput.datum (Links L) := by
  obtain ⟨Y,R,h⟩ := sgl_exists
  obtain ⟨e,o,b,c,K,L,pin,s,obs,z,ee,be,eqs,unique,degree,_,both,read,_⟩ := hs_exact_select h
  obtain ⟨left,right⟩ := (eqs K L).mp obs
  obtain ⟨ku,lu⟩ := hs_exact_units s pin
  exact ⟨Y,R,e,o,b,c,K,L,h,s,pin,z,ee,be,degree,ku,lu,hs_exact_cells s pin,left,right,
    unique,both,read⟩

#print axioms hs_exact_criterion
#print axioms hs_exact_decode
#print axioms hs_exact_equations
#print axioms hs_exact_every_mark
#print axioms hs_exact_repeat
#print axioms hs_exact_return_iff
#print axioms hs_exact_units
#print axioms hs_exact_presentations
#print axioms hs_exact_select
#print axioms hs_exact_cells
#print axioms hs_exact_selected_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
