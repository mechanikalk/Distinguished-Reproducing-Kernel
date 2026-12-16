import NativeRelationalFrameDual

/-! The origin is the only point fixed under every incidence correspondence. Use homogeneity followed by a single exchange. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Still (Q : X → X → Prop) (x : X) :=
  ∀ D, Bridge Q Q D → ∀ y, D x y → y=x

def Invariant (Q : X → X → Prop) (U : X → Prop) :=
  ∀ D, Bridge Q Q D → ∀ x y, D x y → U x → U y

theorem still_iff (p : Spine Q e f o) : Still Q x ↔ x=o := by
  constructor
  · intro h
    obtain ⟨D,a,d,v,r⟩ := p.orbits.transitive x
    have rx : Radial Q e x := h D d a v ▸ r
    obtain ⟨S,g,_,fe,_⟩ := p.exchange
    obtain ⟨y,t⟩ := g.left x
    have xx : S x x := h S g y t ▸ t
    exact p.silent rx (g.same fe (p.bridge_pin g) xx ((p.low x).mp rx))
  rintro rfl _ g _ t
  exact p.pin ((g.origin t).mp p.origin)

theorem invariant_unique (p : Spine Q e f o) {U : X → Prop}
    (h : Invariant Q U) (u : U x) (j : ∀ y, U y → y=x) : x=o :=
  (still_iff p).mp fun D g y d => j _ (h D g _ _ d u)

theorem moves_unit (h : Pointed Q e) : ∃ D x, Bridge Q Q D ∧ D e x ∧ x≠e := by
  obtain ⟨f,o,m⟩ := h
  have p := m.realizes.spine
  obtain ⟨D,j,u,_⟩ := p.exchange
  exact ⟨D,f,j,u,fun eq => p.live (eq ▸ p.high)⟩

theorem no_invariant_unit (h : Pointed Q e) {U : X → Prop} (mark : U e)
    (inv : Invariant Q U) : ∃ x, U x ∧ x≠e := by
  obtain ⟨_,_,j,u,n⟩ := moves_unit h
  exact ⟨_,inv _ j _ _ u mark,n⟩

#print axioms Still
#print axioms Invariant
#print axioms still_iff
#print axioms invariant_unique
#print axioms moves_unit
#print axioms no_invariant_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection
