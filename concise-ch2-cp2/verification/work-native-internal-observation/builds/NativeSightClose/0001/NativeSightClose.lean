import NativeSightReverse

/-! Entrywise agreement suffices for reflection. The hit and containment tests are complete for invariant propositions about the whole table. -/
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

theorem Reflects.congr (m : Reflects K) (h : Agree K L) : Reflects L := by
  obtain ⟨e,f,o,w⟩ := m.window
  have t := m.tests w
  have v := (m.observed w).renew
  have eq : Agree L (Renew (Links K) e f o) := fun x y z => (h x y z).symm.trans (v x y z)
  have s := survey_change (renew_output t).1 (L:=L) (fun x y z => (eq x y z).symm)
  exact datum_reflects (s.near.datum ((renew_fixed s).mp eq))

theorem Reflects.fold (m : Reflects K) (r : Reply K L) :
    Reflects L ∧ (∃ T, Reply L T) ∧ ∀ T, Reply L T → Agree K T := by
  have h := MatchesAll.same m r
  have g := m.congr h
  obtain ⟨x,y,z,k⟩ := g.live
  obtain ⟨T,t,_⟩ := MatchesAll.member g k
  exact ⟨g,⟨T,t⟩,fun _ v x y z => (h x y z).trans (MatchesAll.same g v x y z)⟩

theorem Reflects.cells (m : Reflects K) (x y z : X) :
    (K x y z ↔ ∀ L, Reply K L → L x y z) ∧ (K x y z ↔ ∃ L, Reply K L ∧ L x y z) :=
  ⟨m.propositions (fun T => T x y z) (fun _ _ a => (a x y z).mp),
    MatchesAll.member m,fun ⟨_,r,k⟩ => (MatchesAll.same m r x y z).mpr k⟩

theorem reflects_propositions : Reflects K ↔
    ∀ P : (X → X → X → Prop) → Prop, (∀ A B, Agree A B → P A → P B) →
      (P K ↔ ∀ L, Reply K L → P L) := by
  refine ⟨Reflects.propositions,fun h W => ⟨h (fun A => Hits A W) ?_,h (fun A => Subtable A W) ?_⟩⟩
  · rintro _ _ g ⟨x,y,z,k,w⟩
    exact ⟨x,y,z,(g x y z).mp k,w⟩
  exact fun _ _ g s x y z k => s x y z ((g x y z).mpr k)

#print axioms Reflects.congr
#print axioms Reflects.fold
#print axioms Reflects.cells
#print axioms reflects_propositions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
