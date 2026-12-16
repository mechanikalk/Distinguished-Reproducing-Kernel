import NativeContactOverlap

/-! A unique occurring label missed on a whole row lets the graph select its own contacts and unit. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (h : FactorGeometry Q e f o) (hv : RowGraph Q e f o A)
include h hv

theorem missing_unit (m : SingleMissing A) (a : X) : Flow.UnitMark A a ↔ a=e := by
  obtain ⟨r,s,c⟩ := cut_exists h
  have k := contact_cut h hv c
  have eq := (missing_exact h hv).mp m
  have d := measurement_values (A:=A) h (endpoint_diagonal h r)
  obtain ⟨b,t,n⟩ := contact_missing h hv c
  refine Iff.trans ?_ (cut_marks h hv c a).1
  refine and_congr ?_ (not_congr ((eq.origin a).trans (k.origin a).symm))
  constructor
  · rintro (⟨x,l⟩|l)
    · have g := measurement_values (A:=A) h (endpoint_diagonal h x)
      rcases hv with v|v
      · exact .inl ((d.1 v a).mpr ((g.1 v a).mp l))
      exact .inl ((d.2 v a).mpr ((g.2 v a).mp l))
    exact .inr (m b a n l ▸ t)
  rintro (l|l)
  · exact .inl ⟨_,l⟩
  have u := measurement_values (A:=A) h (endpoint_contact h c)
  have w : b=a := by
    rcases hv with v|v
    · exact ((u.1 v b).mp t).trans ((u.1 v a).mp l).symm
    exact ((u.2 v b).mp t).trans ((u.2 v a).mp l).symm
  exact .inr (w ▸ n)

theorem one_arithmetic : SingleMissing A ↔
    Equivalent (Flow.Contact A) Q ∧ (∀ a, Flow.UnitMark A a ↔ a=e) ∧
    (∃ r s, Flow.Contact A r s) ∧
    ∀ r s, Flow.Contact A r s → CutArithmetic A r s Q e f o := by
  refine ⟨fun m => ?_,fun w => (missing_exact h hv).mpr w.1⟩
  obtain ⟨r,s,c⟩ := cut_exists h
  have eq := (missing_exact h hv).mp m
  exact ⟨eq,missing_unit h hv m,⟨r,s,contact_missing h hv c⟩,fun _ _ k =>
    cut_arithmetic h hv ((eq _ _).mp k)⟩

theorem one_unique (m : SingleMissing A)
    (g : FactorGeometry P a i j) (w : RowGraph P a i j A) : Equivalent Q P ∧ e=a ∧ o=j := by
  obtain ⟨r,s,c⟩ := cut_exists h
  exact cut_overlap h hv g w c (((missing_exact g w).mp m r s).mp (contact_missing h hv c))

#print axioms missing_unit
#print axioms one_arithmetic
#print axioms one_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
