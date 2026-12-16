import SignedExactTableDirection
import SignedExactDecision

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {K : X → X → X → Prop} {e f o : X} {Z : Prop}

/-- Restrict every position of the two original tables to the same
    carrier. The output comparison quantifies over the old carrier as
    well, so losing an old value is detectable. -/
def hs_exact_table_slice (K : X → X → X → Prop) (e o : X) (Z : Prop) :=
  let Y := {x // Aligned (Links K) e x ∨ Z}
  let R := hs_exact_slice (Links K) e Z
  let U := fun x y z : Y => K x.val y.val z.val
  let V := fun x y z : Y => hs_dual K x.val y.val z.val
  ∃ a b : Y, a.val=e ∧ b.val=o ∧ hs_exact_local R a b ∧
    Equivalent R (Links U) ∧ ConstantRow U b a ∧ Thin (Links U) ∧
    DistinctAxis (Links U) a ∧
    (∀ x y z, U x y z ↔ K x.val y.val z.val) ∧
    (∀ x y : Y, ∃ z : Y, Aligned R a z ∧
      (∀ t : X, K x.val y.val t ↔ t=z.val) ∧ (∀ t : Y, U x y t ↔ t=z)) ∧
    ((∃ j, Same R j b a) ↔ Z) ∧
    (WholeComparison U ↔ Z) ∧ (rax_solution (Links U) a U V ↔ Z) ∧
    ((∃ i A B, rax_solution (Links U) i A B) ↔ Z)

/-- A constant row on the smaller carrier cannot give a spurious
    contact. Its source must be the old blank, since having even a
    single ambient contact there would refute the double negation. -/
theorem hs_exact_table_restrict (r : ReturnsAt K e f o)
    (h : hs_exact_exchange (Links K) e o) (nn : ¬ ¬ Z) :
    hs_exact_table_slice K e o Z := by
  let Y := {x // Aligned (Links K) e x ∨ Z}
  let R := hs_exact_slice (Links K) e Z
  let U := fun x y z : Y => K x.val y.val z.val
  let V := fun x y z : Y => hs_dual K x.val y.val z.val
  obtain ⟨a,b,test,ea,ob⟩ := hs_exact_slice_local h nn
  have sol := (hs_exact_admission r).mp (hs_exact_exchange_datum.mpr ⟨e,o,h⟩)
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have blank {x z : X} (row : ConstantRow K x z) : x=o :=
    r.spine.pin ((am_is_zero w).mpr (((hs_constant_cells w k l).1.mp row).1))
  have row : ConstantRow U b a := by
    intro y
    change K b.val y.val a.val
    exact Eq.mpr (congrArg (K b.val y.val) ea)
      (Eq.mpr (congrArg (fun u => K u y.val e) ob) (r.1.1 y.val))
  have edge (x y : Y) : KernelEdges K x.val y.val ↔ KernelEdges U x y := by
    constructor
    · rintro ⟨z,t,hit,zero⟩
      have eq := (blank zero).trans ob.symm
      exact ⟨b,a,Eq.mp (congrArg (fun u => K x.val y.val u) eq) hit,row⟩
    rintro ⟨z,t,hit,zero⟩
    have empty : Origin (Links K) z.val := by
      intro u touch
      apply nn
      intro yes
      have old : ConstantRow K z.val t.val := fun v => zero ⟨v,.inr yes⟩
      exact r.spine.origin u ((blank old) ▸ touch)
    exact ⟨z.val,e,hit,fun u => (r.spine.pin empty).symm ▸ r.1.1 u⟩
  have links : Equivalent R (Links U) := fun x y => or_congr (edge x y) (edge y x)
  have thin : Thin (Links U) := by
    intro x y same diff
    apply nn
    intro yes
    refine r.thin (show SameRow (Links K) x.val y.val from ?_) (fun eq => diff (Subtype.ext eq))
    intro u
    let t : Y := ⟨u,.inr yes⟩
    exact (links x t).trans ((same t).trans (links y t).symm)
  have radial (x y : Y) : Radial R x y ↔ Radial (Links U) x y := by
    constructor
    · rintro (eq|miss)
      · exact .inl eq
      exact .inr (fun ⟨t,p,q⟩ => miss ⟨t,(links x t).mpr p,(links y t).mpr q⟩)
    rintro (eq|miss)
    · exact .inl eq
    exact .inr (fun ⟨t,p,q⟩ => miss ⟨t,(links x t).mp p,(links y t).mp q⟩)
  have pin : DistinctAxis (Links U) a := by
    obtain ⟨_,zero,_,_,root,swap,_⟩ := test
    intro x y ax same
    exact (hs_exact_exchange_joint zero root swap).1 ((radial a x).mpr ax)
      (fun t => (links y t).trans ((same t).trans (links x t).symm))
  have read := hs_exact_slice_iff h nn
  have anyPair : (∃ i A B, rax_solution (Links U) i A B) ↔ Z := by
    have d : Bridge R (Links U) Eq := by
      refine ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩
      rintro x y _ _ rfl rfl
      exact links x y
    refine (rax_input.symm.trans ((rw_natural d).symm.trans rax_input)).trans ?_
    constructor
    · rintro ⟨i,A,B,s⟩
      exact read.mp (hs_exact_exchange_datum.mpr ⟨a,b,hs_exact_local_restore test s⟩)
    exact fun yes => rax_input.mp (hs_exact_rows_identity.mp (read.mpr yes)).1
  have pair : rax_solution (Links U) a U V ↔ Z := by
    refine ⟨fun s => anyPair.mp ⟨a,U,V,s⟩,?_⟩
    intro yes
    let F := fun x : Y => fun t : X => x.val=t
    have carry (T : X → X → X → Prop) :
        ir_carry F (fun x y z => T x.val y.val z.val) T := by
      intro x y z u v t xu yv zt
      change x.val=u at xu
      change y.val=v at yv
      change z.val=t at zt
      subst u
      subst v
      subst t
      exact Iff.rfl
    exact hs_name_pull (F := F) (e := a) sol (fun x => ⟨x.val,rfl⟩)
      (fun x => ⟨⟨x,.inr yes⟩,rfl⟩) (carry K) (carry (hs_dual K)) ea
  refine ⟨a,b,ea,ob,test,links,row,thin,pin,fun _ _ _ => Iff.rfl,?_,?_,?_,pair,anyPair⟩
  · intro x y
    obtain ⟨z,cell,_⟩ := (ac_total w x.val y.val).1
    have hit := (k x.val y.val z).mpr cell
    have rz : Radial (Links K) e z := r.expand.label_axis ⟨x.val,y.val,hit⟩
    let c : Y := ⟨z,.inl (rw_align rz)⟩
    have az : Radial R a c := by
      have old : Radial (Links K) a.val c.val := ea.symm ▸ rz
      rcases old with eq|miss
      · exact .inl (Subtype.ext eq)
      exact .inr (fun ⟨t,p,q⟩ => miss ⟨t.val,p,q⟩)
    refine ⟨c,rw_align az,fun t => ⟨fun g => datum_functional r.datum _ _ _ _ g hit,
      fun eq => eq.symm ▸ hit⟩,?_⟩
    intro t
    exact ⟨fun g => Subtype.ext (datum_functional r.datum _ _ _ _ g hit),
      fun eq => Eq.mpr (congrArg (U x y) eq) hit⟩
  · constructor
    · rintro ⟨j,same⟩
      exact read.mp (hs_exact_table_iff.mpr ⟨a,b,U,j,test,links,row,same⟩)
    intro yes
    obtain ⟨_,_,_,s,_⟩ := hs_exact_criterion.mp (read.mpr yes)
    obtain ⟨_,_,⟨j,_,quiet⟩,_⟩ := hs_exact_quiet_iff.mp (hs_exact_local_restore test s)
    exact ⟨j,fun t jt => ⟨fun hit => (test.2.1 t hit).elim,fun hit => (quiet t jt hit).elim⟩⟩
  refine ⟨?_,fun yes => (hs_name_point (pair.mpr yes) thin pin).1⟩
  intro whole
  obtain ⟨i,j,z,p⟩ := comparison_one.mp whole
  have same : Same R j z i := fun t jt => (links z t).trans
    (((p.spine.low i).mp (.inl rfl) t ((radial j t).mp jt)).trans (links i t).symm)
  have zero : Origin R z := fun t hit => p.spine.origin t ((links z t).mp hit)
  have outside : ∃ x, ¬ Aligned R a x :=
    (hs_exact_table_entry test links zero p.1.1 same).elim (fun v => ⟨i,v⟩) (fun v => ⟨j,v⟩)
  exact read.mp (hs_exact_exchange_datum.mpr ⟨a,b,hs_exact_local_iff.mpr ⟨test,outside⟩⟩)

/-- One table before any proposition is chosen. All the restrictions
    use its original marks, entries and scalar values. -/
theorem hs_exact_table_example :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      WholeComparison K ∧ ReturnsAt K e f o ∧ hs_exact_exchange (Links K) e o ∧
      rax_solution (Links K) e K (hs_dual K) ∧
      ∀ Z : Prop, hs_exact_table_slice K e o (Z ∨ ¬ Z) := by
  obtain ⟨X,Q,input⟩ := sgl_exists
  obtain ⟨_,_,_,Y,U,_,a,_,_,_,_,_,_,_,_,_,whole,point,j,b,r⟩ := hs_exact_separate input
  have datum := (hs_exact_admission_point whole).mpr point
  have axis : DistinctAxis (Links U) a := fun {_ _} rx yx => r.spine.axis rx yx
  have scan := hs_exact_scan_build (hs_exact_rows_identity.mp datum).1 r.spine.unit axis r.spine.origin
  have full := hs_exact_exchange_iff.mpr ⟨scan,r.spine.unit⟩
  refine ⟨Y,U,a,j,b,whole,r,full,(hs_exact_admission r).mp datum,?_⟩
  exact fun Z => hs_exact_table_restrict r full (fun no => no (.inr (fun z => no (.inl z))))

/-- Even on a thin total table with unique scalar readings and an
    unchanged unit, supplying the missing ray in general decides every
    proposition. Conversely excluded middle supplies such a ray. -/
theorem hs_exact_table_rule :
    (∀ (Y : Type) (R : Y → Y → Prop) (U : Y → Y → Y → Prop) a b,
      hs_exact_local R a b → Equivalent R (Links U) → ConstantRow U b a →
      Thin (Links U) → DistinctAxis (Links U) a →
      (∀ x y, ∃ z, Aligned R a z ∧ ∀ t, U x y t ↔ t=z) →
      ∃ j, Same R j b a) ↔ ∀ Z : Prop, Z ∨ ¬ Z := by
  constructor
  · intro recover Z
    obtain ⟨_,_,_,_,_,_,_,_,_,all⟩ := hs_exact_table_example
    obtain ⟨a,b,_,_,test,links,row,thin,pin,_,total,read,_⟩ := all Z
    apply read.mp
    refine recover _ _ _ a b test links row thin pin ?_
    intro x y
    obtain ⟨z,az,_,only⟩ := total x y
    exact ⟨z,az,only⟩
  intro em Y R U a b test _ _ _ _ _
  have full := (em (hs_exact_exchange R a b)).resolve_right (hs_exact_local_possible test)
  obtain ⟨_,_,⟨j,_,quiet⟩,_⟩ := hs_exact_quiet_iff.mp full
  exact ⟨j,fun t jt => ⟨fun hit => (test.2.1 t hit).elim,fun hit => (quiet t jt hit).elim⟩⟩

#print axioms hs_exact_table_slice
#print axioms hs_exact_table_restrict
#print axioms hs_exact_table_example
#print axioms hs_exact_table_rule
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
