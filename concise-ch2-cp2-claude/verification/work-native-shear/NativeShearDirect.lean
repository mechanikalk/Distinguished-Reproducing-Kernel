import NativeShearExact
import NativeShearReverse

/-! Derive both signed labels directly, then identify the marked fixed states of the new tests with the earlier compact-dual predicates. -/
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

def SelfConsistent (K : X → X → X → Prop) (e f o : X) :=
  Reconstructs (KernelEdges K) e f o K

def MatchedPair (K L : X → X → X → Prop) (e f o : X) :=
  SelfConsistent K e f o ∧ Agree L (ReverseValue (KernelEdges K) e K)

def AdmitsPair (Q : X → X → Prop) :=
  ∃ e f o K, Reconstructs Q e f o K

theorem direct_dual :
    Reconstructs Q e f o K ↔ Start Q e f o ∧ Agree K (Dual Q e true) := by
  refine reconstructs_recorded.trans ⟨?_,?_⟩
  · rintro ⟨s,h⟩
    exact ⟨s,fun x y z => (h x y z).trans (recorded_dual s x y z)⟩
  rintro ⟨s,h⟩
  exact ⟨s,fun x y z => (h x y z).trans (recorded_dual s x y z).symm⟩

theorem Reconstructs.both (h : Reconstructs Q e f o K) :
    Equivalent Q (KernelEdges K) ∧ Agree K (Dual Q e true) ∧
      Agree (ReverseValue Q e K) (Dual Q e false) := by
  obtain ⟨s,v⟩ := reconstructs_recorded.mp h
  exact ⟨fun x y => (recorded_edges s x y).trans (v.edges x y).symm,
    (direct_dual.mp h).2,reverse_value s v⟩

theorem Reconstructs.unique (h : Reconstructs Q e f o K)
    (g : Reconstructs Q e i j L) : o=j ∧ Agree K L ∧
      Agree (ReverseValue Q e K) (ReverseValue Q e L) := by
  have l := h.both
  have r := g.both
  exact ⟨(direct_dual.mp g).1.1.spine.pin (direct_dual.mp h).1.1.spine.origin,
    fun x y z => (l.2.1 x y z).trans (r.2.1 x y z).symm,
    fun x y z => (l.2.2 x y z).trans (r.2.2 x y z).symm⟩

theorem self_consistent : SelfConsistent K e f o ↔ Datum K e f o := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨s,v⟩ := direct_dual.mp h
    exact datum_iff.mpr ⟨s.1.spine,s.from_contact,(commute_abelian s.1.spine).mp s.2.1,v⟩
  obtain ⟨p,a,c,v⟩ := datum_iff.mp h
  obtain ⟨_,_,orig,_,w,g⟩ := a
  exact direct_dual.mpr ⟨⟨weak_sketch_iff.mpr p,(commute_abelian p).mpr c,
    (contact_iff p).mpr ⟨_,_,orig,w,g⟩⟩,v⟩

theorem matched_iff : MatchedPair K L e f o ↔ Polar.Closure K L e f o := by
  refine Iff.trans ?_ Polar.closure_iff.symm
  constructor
  · rintro ⟨d,h⟩
    have t := self_consistent.mp d
    obtain ⟨p,a,c,b⟩ := datum_iff.mp t
    exact partners_iff.mpr ⟨p,a,c,b,fun x y z =>
      (h x y z).trans ((Reconstructs.both d).2.2 x y z)⟩
  intro g
  have h := self_consistent.mpr g.1
  exact ⟨h,fun x y z => ((partners_iff.mp g).2.2.2.2 x y z).trans
    ((Reconstructs.both h).2.2 x y z).symm⟩

theorem admits_iff : AdmitsPair Q ↔ Reproducing Q := by
  constructor
  · rintro ⟨_,_,_,_,h⟩
    exact ⟨_,_,_,slide_test_iff.mpr (direct_dual.mp h).1⟩
  rintro ⟨_,_,_,t⟩
  exact ⟨_,_,_,_,reconstructs_recorded.mpr ⟨slide_test_iff.mp t,fun _ _ _ => Iff.rfl⟩⟩

#print axioms SelfConsistent
#print axioms MatchedPair
#print axioms AdmitsPair
#print axioms direct_dual
#print axioms Reconstructs.both
#print axioms Reconstructs.unique
#print axioms self_consistent
#print axioms matched_iff
#print axioms admits_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
