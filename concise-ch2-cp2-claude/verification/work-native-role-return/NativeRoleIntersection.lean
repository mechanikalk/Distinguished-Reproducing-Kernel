import NativeRoleGround
import NativeRoleContrast

/-! The one-step and all-derivations constructions give the same result on every candidate, even on a union of degrees. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem DiagonalClosed.returns (g : DiagonalClosed Q K e f o) :
    Agree (Derives Q K e f o) (Necessary Q e f o) :=
  fun x y z => (derivation_scan g.1.spine g.order K x y z).trans
    ((observe_renew g.1.spine g.1.contact g.1.edges g.1.probes x y z).trans
      (necessary_renew g.tests x y z).symm)

theorem Derives.result (g : DiagonalClosed Q K e f o) :
    let T := Derives Q K e f o
    Founded T e f o ∧ Irredundant Q T e f o ∧ Equivalent Q (Participation T) ∧
    (HasReturn Q K e f o ↔ Subtable T K) ∧
    (Irredundant Q K e f o ↔ Agree K T) := by
  let T := Derives Q K e f o
  have d := g.tests
  have eq : Agree T (Renew Q e f o) := fun x y z =>
    (g.returns x y z).trans (necessary_renew d x y z)
  have v := survey_change (renew_output d).1 (L:=T) (fun x y z => (eq x y z).symm)
  have fix := v.near.datum ((renew_fixed v).mp eq)
  have r := role_fixed_iff.mpr fix
  refine ⟨founded_iff.mpr fix,irredundant_iff.mpr (minimal_role_iff.mpr ⟨r,v.near.edges⟩),
    fun x y => (v.near.edges x y).trans (r.edges x y).symm,?_,?_⟩
  · exact g.return_iff.trans ⟨fun inc x y z h => inc x y z ((eq x y z).mp h),
      fun inc x y z h => inc x y z ((eq x y z).mpr h)⟩
  constructor
  · intro small x y z
    exact (minimal_is_least (irredundant_iff.mp small) x y z).trans (g.returns x y z).symm
  intro self
  have back : Agree K (Renew Q e f o) := fun x y z => (self x y z).trans (eq x y z)
  have survey := survey_change (renew_output d).1 (L:=K) (fun x y z => (back x y z).symm)
  exact irredundant_iff.mpr (minimal_role_iff.mpr
    ⟨role_fixed_iff.mpr (survey.near.datum ((renew_fixed survey).mp back)),g.1.edges⟩)

theorem derivation_idempotent (g : DiagonalClosed Q K e f o) :
    let T := Derives Q K e f o
    Agree (Derives Q T e f o) T ∧
      ∀ L, DiagonalClosed Q L e f o → Agree (Derives Q L e f o) T := by
  obtain ⟨_,i,_⟩ := Derives.result g
  have h := (alternative_iff.mp i.1).1.1
  have all (L) (s : DiagonalClosed Q L e f o) (x y z) :=
    (s.returns x y z).trans (g.returns x y z).symm
  exact ⟨all _ h,all⟩

theorem alternatives_exist :
    (∃ K, Alternative Q K e f o) ↔ DualTests Q e f o :=
  ⟨fun ⟨_,g⟩ => (alternative_iff.mp g).1.1.tests,fun d => ⟨_,renew_alternative d⟩⟩

theorem necessary_solution (existsInput : ∃ K, Alternative Q K e f o) :
    let T := Necessary Q e f o
    Irredundant Q T e f o ∧ Founded T e f o ∧ Equivalent Q (KernelEdges T) ∧
      ∀ L, Irredundant Q L e f o ↔ Agree L T := by
  have d := alternatives_exist.mp existsInput
  have eq := necessary_renew d
  have v := survey_change (renew_output d).1 (L:=Necessary Q e f o) (fun x y z => (eq x y z).symm)
  have k := v.near.datum ((renew_fixed v).mp eq)
  refine ⟨irredundant_iff.mpr (minimal_role_iff.mpr ⟨role_fixed_iff.mpr k,v.near.edges⟩),
    founded_iff.mpr k,v.near.edges,?_⟩
  intro L
  refine ⟨fun r => minimal_is_least (irredundant_iff.mp r),fun w => ?_⟩
  have s := survey_change v (L:=L) (fun x y z => (w x y z).symm)
  have fix := s.near.datum ((renew_fixed s).mp (fun x y z => (w x y z).trans (eq x y z)))
  exact irredundant_iff.mpr (minimal_role_iff.mpr ⟨role_fixed_iff.mpr fix,s.near.edges⟩)

#print axioms DiagonalClosed.returns
#print axioms Derives.result
#print axioms derivation_idempotent
#print axioms alternatives_exist
#print axioms necessary_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
