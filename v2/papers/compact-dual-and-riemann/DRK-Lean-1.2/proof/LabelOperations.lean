import LabelAgreement

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f : X}

/-- Test a sum table using only the empty rows and restrictions to lines
of the single observed relation. -/
def LabelPlus (B : X → X → Prop) (x y z : X) : Prop :=
  let blank := fun b => ∀ t, ¬ B b t
  let along := fun b i j => ∀ t, LabelLine B b t → (B i t ↔ B j t)
  ∃ S : X → X → X → Prop,
    (∀ i j, ∃ l, S i j l) ∧
    (∀ b, blank b → ∀ i, S b i i ∧ S i b i) ∧
    (∀ b i u j v l m, ¬ blank b → along b i u → along b j v →
      S i j l → S u v m → along b l m) ∧ S x y z

/-- After three steps every output has the same observed row as the
starting point. The identity is allowed. -/
def LabelTurn (B A : X → X → Prop) : Prop :=
  let blank := fun b => ∀ t, ¬ B b t
  let along := fun b i j => ∀ t, LabelLine B b t → (B i t ↔ B j t)
  (∀ x, ∃ y, A x y) ∧
  (∀ b x y u v, ¬ blank b → A x u → A y v → along b x y → along b u v) ∧
  (∀ b, blank b → A b b) ∧
  ∀ x y z t, A x y → A y z → A z t → ∀ i, B t i ↔ B x i

/-- A single pair-only output determines intrinsic addition and the blank.
Every turn acts by one scalar on all positions and every cube root of one
provides such a turn. -/
theorem label_operations (w : rw_marked Q e o f M D P)
    (fib : LabelFibreLaw Q e o K L) (agree : LabelAgreementLaw Q e o K L)
    (H : X → Prop) (k : X)
    (only : TraceOnlyPair (thermal_rebuild_trace (PairedOutputs Q e o K L) H) k)
    (B : X → X → Prop)
    (same : ∀ x y, B x y ↔ thermal_rebuild_trace (PairedOutputs Q e o K L) H x y k) :
    (∀ x y z, LabelPlus B x y z ↔ IntrinsicSum Q x y z) ∧
    (∀ x, (∀ t, ¬ B x t) ↔ Origin Q x) ∧
    (∀ A, LabelTurn B A → ∃ r, hs_cube Q e o r e ∧
      ∀ x y, A x y → am_mul Q e o r x y) ∧
    (∀ r, hs_cube Q e o r e → LabelTurn B (am_mul Q e o r)) := by
  let C := fun x y => thermal_rebuild_trace (PairedOutputs Q e o K L) H x y k
  obtain ⟨_,_,_,empty,_⟩ := fib H k only
  obtain ⟨_,direction,rows⟩ := agree H k only
  have blank : ∀ x, (∀ t, ¬ B x t) ↔ Origin Q x := by
    intro x
    refine Iff.trans ?_ ((empty x).trans (am_is_zero w).symm)
    exact ⟨fun h t hit => h t ((same x t).mpr hit),
      fun h t hit => h t ((same x t).mp hit)⟩
  have live : ∀ x, (¬ ∀ t, ¬ B x t) ↔ ¬ Origin Q x :=
    fun x => ⟨fun n h => n ((blank x).mpr h), fun n h => n ((blank x).mp h)⟩
  have line : ∀ b x, LabelLine B b x ↔ LabelLine C b x := by
    intro b x
    constructor
    · rintro ⟨t,⟨i,ti⟩,avoid⟩
      exact ⟨t,⟨i,(same t i).mp ti⟩,fun z tz h =>
        avoid z ((same t z).mpr tz) (h.imp (same b z).mpr (same x z).mpr)⟩
    rintro ⟨t,⟨i,ti⟩,avoid⟩
    exact ⟨t,⟨i,(same t i).mpr ti⟩,fun z tz h =>
      avoid z ((same t z).mp tz) (h.imp (same b z).mp (same x z).mp)⟩
  have along : ∀ b, ¬ Origin Q b → ∀ x y,
      (∀ z, LabelLine B b z → (B x z ↔ B y z)) ↔ Same Q b x y := by
    intro b nb x y
    refine Iff.trans ?_ (direction b (fun bo => nb ((am_is_zero w).mpr bo)) x y)
    exact ⟨fun h z l => (same x z).symm.trans
        ((h z ((line b z).mpr l)).trans (same y z)),
      fun h z l => (same x z).trans
        ((h z ((line b z).mp l)).trans (same y z).symm)⟩
  have row : ∀ x y, (∀ i, B x i ↔ B y i) ↔ SameRow Q x y := by
    intro x y
    refine Iff.trans ?_ (rows x y)
    exact ⟨fun h i => (same x i).symm.trans ((h i).trans (same y i)),
      fun h i => (same x i).trans ((h i).trans (same y i).symm)⟩
  refine ⟨?_,blank,?_,?_⟩
  · intro x y z
    constructor
    · rintro ⟨S,total,zero,compat,hit⟩
      refine ⟨S,⟨total,fun {b} ob => zero b ((blank b).mpr ob),?_⟩,hit⟩
      intro b i u j v l m nb iu jv ij uv
      exact (along b nb l m).mp (compat b i u j v l m ((live b).mpr nb)
        ((along b nb i u).mpr iu) ((along b nb j v).mpr jv) ij uv)
    rintro ⟨S,probe,hit⟩
    refine ⟨S,probe.total,fun b ob => probe.zero ((blank b).mp ob),?_,hit⟩
    intro b i u j v l m nb iu jv ij uv
    have n := (live b).mp nb
    exact (along b n l m).mpr (probe.compatible n
      ((along b n i u).mp iu) ((along b n j v).mp jv) ij uv)
  · rintro A ⟨total,preserve,fixBlank,third⟩
    obtain ⟨r,er⟩ := total e
    have scale : ∀ x y, A x y → am_mul Q e o r x y := by
      intro x y xy
      refine (ad_iff w (an_group w)).mpr
        ⟨A,total,?_,fixBlank o ((blank o).mpr (ra_origin w)),er,xy⟩
      intro b i j u v nb iu jv ij
      exact (along b nb u v).mp (preserve b i j u v ((live b).mpr nb) iu jv
        ((along b nb i j).mpr ij))
    obtain ⟨s,rs⟩ := total r
    obtain ⟨t,st⟩ := total s
    have te := (row t e).mp (third e r s t er rs st)
    exact ⟨r,⟨s,scale r s rs,am_move w (scale s t st) am_refl am_refl te⟩,scale⟩
  intro r cube
  have rr := (cube_input w cube).1
  obtain ⟨s,sq,prod⟩ := cube
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    obtain ⟨y,xy,_⟩ := am_total w rr x
    exact ⟨y,xy⟩
  · intro b x y u v nb xu yv xy
    have n := (live b).mp nb
    exact (along b n u v).mpr (ad_compare w n xu yv ((along b n x y).mp xy))
  · intro b ob
    have bo := (am_is_zero w).mp ((blank b).mp ob)
    exact am_move w (am_zero_right w rr) am_refl (am_rev bo) (am_rev bo)
  intro x y z t xy yz zt
  have ex := am_compose w prod (am_compose w sq xy yz) zt
  exact (row t x).mpr (am_congr w ex am_one_left am_refl am_refl)

#print axioms label_operations
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
