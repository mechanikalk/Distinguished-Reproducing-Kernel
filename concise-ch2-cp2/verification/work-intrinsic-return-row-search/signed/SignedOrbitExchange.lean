import SignedFrameData

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Move two comparisons with a shared second input and output.
    Each pair need only send contacts to contacts. The two pairs
    need only agree on the displayed positions. -/
def hs_interchange (Q : X → X → Prop) (e : X) :=
  let carries (x y u v : X) := ∃ H G, pmv_pair Q H G ∧ H x u ∧ G y v
  ∀ a, Aligned Q e a → Origin Q a ∨
    ∃ u v, carries e v u e ∧ carries u v a e

/-- Any set stable under both kinds of crossing is stable under
    two consecutive steps of one leg. The middle partner is chosen
    by coverage. -/
theorem hs_orbit_double (sym : ∀ x y, Q x y → Q y x)
    {S : X → Prop}
    (stable : ∀ H G, sc_pair Q H G → ∀ x z y, S x → H x z → (G z y ∨ G y z) → S y)
    (pair : sc_pair Q H G) (sx : S x) (xi : H x i) (iy : H i y) : S y := by
  obtain ⟨b,bi⟩ := pair.2.1.2.1 i
  have sb := stable H G pair x i b sx xi (.inr bi)
  exact stable G H (sc_swap sym pair) b i y sb bi (.inl iy)

/-- Change coordinates by A. One crossing goes from y to the image
    of a predecessor of e. Two steps of the conjugate of H then
    reach x. Neither commutation nor an inverse function is used. -/
theorem hs_orbit_pass (sym : ∀ x y, Q x y → Q y x)
    {S : X → Prop}
    (stable : ∀ H G, sc_pair Q H G → ∀ x z y, S x → H x z → (G z y ∨ G y z) → S y)
    (first : sc_pair Q H G) (second : sc_pair Q A B)
    (eu : H e u) (ve : G v e) (ux : A u x) (vy : B v y) (sy : S y) : S x := by
  obtain ⟨i,ie⟩ := first.1.2.1 e
  obtain ⟨p,ip⟩ := second.1.1 i
  obtain ⟨k,ek⟩ := second.1.1 e
  have shift := sc_join (rb_shift_back first) second
  have back := rb_shift_back (sc_swap sym shift)
  have sp := stable _ _ back y e p sy ⟨v,ve,vy⟩ (.inr ⟨i,ie,ip⟩)
  have turn := sc_join (sc_join (rb_shift_back second) first) second
  exact hs_orbit_double sym stable turn sp (i := k) ⟨e,⟨i,ip,ie⟩,ek⟩ ⟨u,⟨e,ek,eu⟩,ux⟩

/-- The two endpoints agree in every class stable under crossings.
    The common intermediate pair may be unrelated to the unit. -/
theorem hs_orbit_iff (sym : ∀ x y, Q x y → Q y x)
    {S : X → Prop}
    (stable : ∀ H G, sc_pair Q H G → ∀ x z y, S x → H x z → (G z y ∨ G y z) → S y)
    (first : sc_pair Q H G) (second : sc_pair Q A B)
    (eu : H e u) (ve : G v e) (ux : A u x) (vy : B v y) : S x ↔ S y :=
  ⟨hs_orbit_pass sym stable (rb_shift_back (sc_swap sym first)) (sc_swap sym second)
      ve eu vy ux,
    hs_orbit_pass sym stable first second eu ve ux vy⟩

#print axioms hs_interchange
#print axioms hs_orbit_double
#print axioms hs_orbit_pass
#print axioms hs_orbit_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
