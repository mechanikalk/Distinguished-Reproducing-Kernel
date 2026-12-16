import NativeTotalRows

/-! Close substitutions under chaining. Agreement with the saturated reading forces each substitution to preserve all labels. -/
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

def ChainAt (K : X → X → X → Prop) (e f x u : X) :=
  ∀ P : X → Prop, (∀ a b, Variation K e f a b → P a → P b) → P x → P u

def SaturatedRead (K : X → X → X → Prop) (e f : X) (L : X → X → X → Prop) (x y z : X) :=
  ∃ u v, ChainAt K e f x u ∧ ChainAt K e f y v ∧ L u v z

theorem chain_at_self (K : X → X → X → Prop) (e f x : X) : ChainAt K e f x x :=
  fun _ _ h => h

theorem chain_at_prepend (a : Variation K e f x y) (c : ChainAt K e f y u) :
    ChainAt K e f x u :=
  fun P step h => c P step (step x y a h)

theorem saturated_motion (m : Agree K (SaturatedRead K e f L)) :
    Transport K (Variation K e f) := by
  have pull {x y u v z : X} (a : Variation K e f x u) (b : Variation K e f y v) (h : K u v z) :
      K x y z := by
    obtain ⟨_,_,l,r,k⟩ := (m u v z).mp h
    exact (m x y z).mpr ⟨_,_,chain_at_prepend a l,chain_at_prepend b r,k⟩
  exact ⟨fun x => ⟨x,variation_self K e f x⟩,fun x => ⟨x,variation_self K e f x⟩,
    fun a b _ => ⟨pull a.symm b.symm,pull a b⟩⟩

theorem variation_rows (m : Transport K (Variation K e f)) (v : ChainAt K e f x u) :
    SameRow (Links K) x u :=
  v (SameRow (Links K) x)
    (fun _ _ a h t => (h t).trans ((Transport.links m).edge a (variation_self K e f t)))
    (fun _ => Iff.rfl)

theorem saturated_restore (m : Transport K (Variation K e f))
    (r : ∀ x y u v, SameRow (Links K) x u → SameRow (Links K) y v →
      ∀ z, L x y z ↔ L u v z) : Agree (SaturatedRead K e f L) L := by
  intro x y z
  constructor
  · rintro ⟨u,v,a,b,h⟩
    exact (r x y u v (variation_rows m a) (variation_rows m b) z).mpr h
  exact fun h => ⟨x,y,chain_at_self K e f x,chain_at_self K e f y,h⟩

#print axioms ChainAt
#print axioms SaturatedRead
#print axioms chain_at_self
#print axioms chain_at_prepend
#print axioms saturated_motion
#print axioms variation_rows
#print axioms saturated_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
