import NativeTotalTest
import NativeTotalInverse

/-! One successful reproduction forces agreement for every productive trial. This reduces the comparison tests to one actual return. -/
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

theorem datum_returns_at (d : Datum K e f o) : ReturnsAt K e f o := by
  have r := saturated_restore (L:=JointRead K e f o) (datum_substitute d)
    (fun _ _ _ _ => joint_read_rows e f o)
  exact ⟨datum_trial d,fun x y z => (datum_joint d x y z).trans (r x y z).symm⟩

theorem returns_at_iff : ReturnsAt K e f o ↔ Datum K e f o :=
  ⟨ReturnsAt.datum,datum_returns_at⟩

theorem datum_full (d : Datum K e f o) : WholeComparison K := by
  refine matches_all_of_same (R:=FullReply K)
    ⟨_,e,f,o,datum_trial d,datum_productive d,rfl⟩ ?_
  rintro _ ⟨_,_,_,p,s,rfl⟩
  exact (datum_returns_at (p.datum s d)).2

theorem comparison_iff : WholeComparison K ↔ Reflects K :=
  ⟨WholeComparison.reflects,fun h => by
    obtain ⟨_,_,_,d⟩ := reflects_iff.mp h
    exact datum_full d⟩

theorem comparison_one : WholeComparison K ↔ ∃ e f o, ReturnsAt K e f o := by
  constructor
  · intro m
    obtain ⟨_,_,_,p,s⟩ := m.trial
    exact ⟨_,_,_,m.returns p s⟩
  rintro ⟨_,_,_,h⟩
  exact datum_full h.datum

theorem single_forces_all (m : ReturnsAt K e f o) (w : Trial K a b c) (s : Productive K a b c) :
    c=o ∧ a=e ∧ ReturnsAt K a b c :=
  ⟨(w.marks m.datum).1,(w.marks m.datum).2,(datum_full m.datum).returns w s⟩

theorem WholeComparison.congr (m : WholeComparison K) (g : Agree K L) : WholeComparison L :=
  comparison_iff.mpr (m.reflects.congr g)

theorem WholeComparison.fold (m : WholeComparison K) (r : FullReply K L) :
    WholeComparison L ∧ (∃ T, FullReply L T) ∧ ∀ T, FullReply L T → Agree K T := by
  have eq := MatchesAll.same m r
  have h := m.congr eq
  obtain ⟨_,_,_,k⟩ := h.live
  obtain ⟨_,q,_⟩ := MatchesAll.member h k
  exact ⟨h,⟨_,q⟩,fun _ t x y z => (eq x y z).trans (MatchesAll.same h t x y z)⟩

theorem WholeComparison.propositions (m : WholeComparison K)
    (P : (X → X → X → Prop) → Prop) (stable : ∀ A B, Agree A B → P A → P B) :
    P K ↔ ∀ L, FullReply K L → P L :=
  MatchesAll.propositions m (full_seed K) P stable

#print axioms datum_returns_at
#print axioms returns_at_iff
#print axioms datum_full
#print axioms comparison_iff
#print axioms comparison_one
#print axioms single_forces_all
#print axioms WholeComparison.congr
#print axioms WholeComparison.fold
#print axioms WholeComparison.propositions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
