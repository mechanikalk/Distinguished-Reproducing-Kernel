import SignedPrior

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

/-- Literal equality of readings after the labels have been aligned
    transports the unit, even for arbitrary unvalidated tables. -/
theorem hs_before_unit (same : ∀ x y z, K x y z ↔ L x y z) :
    ∀ i, hs_unit K i ↔ hs_unit L i := by
  intro i
  exact ⟨fun ⟨x,h⟩ => ⟨x,fun y => (same x y i).mp (h y)⟩,
    fun ⟨x,h⟩ => ⟨x,fun y => (same x y i).mpr (h y)⟩⟩

/-- No need to compare presentations or choose a unit on the new
    table. One old unit fixes all readings at unchanged incidence. -/
theorem hs_before_iff (old : hs_face K) (new : hs_face L) (unit : hs_unit K e) :
    (∀ x y z, K x y z ↔ L x y z) ↔
      Equivalent (Links K) (Links L) ∧ hs_unit L e := by
  constructor
  · intro same
    exact ⟨au_links same,(hs_before_unit same e).mp unit⟩
  rintro ⟨contacts,one⟩
  exact hs_rebuild_unique contacts unit one (hs_rebuild_kept old) (hs_rebuild_kept new)

theorem hs_before_changed (old : hs_face K) (new : hs_face L) (unit : hs_unit K e)
    (contacts : Equivalent (Links K) (Links L)) :
    (¬ ∀ x y z, K x y z ↔ L x y z) ↔ ¬ hs_unit L e := by
  have eq := hs_before_iff old new unit
  exact ⟨fun diff one => diff (eq.mpr ⟨contacts,one⟩),
    fun lost same => lost (eq.mp same).2⟩

/-- Even across the two faces the unit is the same. Their
    incidence differs, so they are different reading tables. -/
theorem hs_before_other (old : hs_face K) :
    hs_face (hs_mate K) ∧ (∀ i, hs_unit K i ↔ hs_unit (hs_mate K) i) ∧
    ¬ ∀ x y z, K x y z ↔ hs_mate K x y z := by
  obtain ⟨valid,diff,units,_⟩ := hs_face_cycle old
  exact ⟨valid,units,fun same => diff (au_links same)⟩

/-- For unvalidated input, compare the actual outputs of the same
    reconstruction rule. A coherent input unit survives each run. -/
theorem hs_before_rebuilt (old : ∃ x y z, hs_rebuild K x y z)
    (new : ∃ x y z, hs_rebuild L x y z)
    (contacts : Equivalent (Links K) (Links L)) (unit : hs_unit K e)
    (other : hs_unit L e) :
    ∀ x y z, hs_rebuild K x y z ↔ hs_rebuild L x y z := by
  have keep {F : X → X → X → Prop} (live : ∃ x y z, hs_rebuild F x y z)
      (one : hs_unit F e) : hs_unit (hs_rebuild F) e := by
    obtain ⟨i,u,coh,o,f,M,D,P,w⟩ := hs_prior_usable.mp live
    have sol := hs_lengths_solution w
    have sel := hs_rebuild_select sol u coh
    rcases (hs_input_faces sol).mp sol with d|d
    · exact (hs_before_unit (sel.1 d) e).mpr ((hs_common_unit sol).1.mpr (coh e one))
    exact (hs_before_unit (sel.2 d) e).mpr ((hs_common_unit sol).2.mpr (coh e one))
  have a := keep old unit
  have b := keep new other
  obtain ⟨_,_,_,hit⟩ := old
  obtain ⟨_,_,_,nextHit⟩ := new
  obtain ⟨s,d⟩ := hs_rebuild_valid hit
  obtain ⟨t,g⟩ := hs_rebuild_valid nextHit
  exact (hs_before_iff s t a).mpr
    ⟨fun x y => (d x y).symm.trans ((contacts x y).trans (g x y)),b⟩

theorem hs_before_origin (h : hs_face K) (row : ConstantRow K o e) :
    Origin (Links K) o := by
  obtain ⟨i,s|s⟩ := hs_face_runs.mp h
  · obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
    exact (am_is_zero w).mpr (((hs_constant_cells w k l).1.mp row).1)
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact (am_is_zero w).mpr (((hs_constant_cells w k l).2.mp row).1)

theorem hs_before_read (h : hs_face K) (blank : Origin (Links K) o)
    (hit : K o x e) : hs_unit K e := by
  obtain ⟨i,s|s⟩ := hs_face_runs.mp h
  · obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
    have row : ConstantRow K o i :=
      (hs_constant_cells w k l).1.mpr ⟨(am_is_zero w).mp blank,am_refl⟩
    exact (hs_common_unit s).1.mpr
      (ac_compact_unique w ((k o x i).mp (row x)) ((k o x e).mp hit))
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have row : ConstantRow K o i :=
    (hs_constant_cells w k l).2.mpr ⟨(am_is_zero w).mp blank,am_refl⟩
  exact (hs_common_unit s).2.mpr
    (ac_partner_unique w ((l o x i).mp (row x)) ((l o x e).mp hit))

/-- At unchanged incidence any one position in the old constant
    row decides agreement of all readings, on either face. -/
theorem hs_before_one (old : hs_face K) (new : hs_face L)
    (contacts : Equivalent (Links K) (Links L)) (row : ConstantRow K o e) (x : X) :
    (∀ a b c, K a b c ↔ L a b c) ↔ L o x e := by
  constructor
  · exact fun same => (same o x e).mp (row x)
  intro hit
  have blank := (contacts.origin o).mp (hs_before_origin old row)
  exact (hs_before_iff old new ⟨o,row⟩).mpr ⟨contacts,hs_before_read new blank hit⟩

/-- For a growing record the comparison is on old entries. The
    old constant row still gives its unit at every old column.
    If the new table is valid and its blank is preserved, this
    already fixes the unit in the entire new table. -/
theorem hs_before_extend {Y : Type} {U : Y → Y → Y → Prop} (embed : X → Y)
    (agree : ∀ x y z, K x y z ↔ U (embed x) (embed y) (embed z))
    (row : ConstantRow K o e) :
    (∀ y, U (embed o) (embed y) (embed e)) ∧
    (hs_face U → Origin (Links U) (embed o) → hs_unit U (embed e)) := by
  have old : ∀ y, U (embed o) (embed y) (embed e) :=
    fun y => (agree o y e).mp (row y)
  exact ⟨old,fun valid blank => hs_before_read valid blank (old o)⟩

#print axioms hs_before_unit
#print axioms hs_before_iff
#print axioms hs_before_changed
#print axioms hs_before_other
#print axioms hs_before_rebuilt
#print axioms hs_before_origin
#print axioms hs_before_read
#print axioms hs_before_one
#print axioms hs_before_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
