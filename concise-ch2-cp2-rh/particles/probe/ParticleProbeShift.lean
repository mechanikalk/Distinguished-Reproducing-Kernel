import ParticleProbeParts
import ParticleProbeDiagonal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The two complementary diagonals determine every coupling. The
    comparison keeps their order but uses no orientation preference. -/
theorem particle_probe_shift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (wf : AxisWeight Q e o K L o F') (wg : AxisWeight Q e o K L e G')
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (ph : SixthPair Q e o a b)
    (kr : TableAction K R') (ks : TableAction K S')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (coupled : Coupling Q e o t K Φ) (other : Coupling Q e o t K Ψ)
    (dr : ∀ x y, R' x y → ∀ z, Φ y x z ↔ Ψ y x z)
    (ds : ∀ x y, S' x y → ∀ z, Φ y x z ↔ Ψ y x z) :
    ∀ x, Equivalent (Φ x) (Ψ x) := by
  have parts := particle_probe_parts w kc lp two three select first second pf pg ph kr ks fr gr
    back coupled other dr ds
  have recover (u v i : X) (D' : X → X → Prop) (pd : PowerSpace Q e o K e D')
      (du : D' u e) (dv : D' v o) (wd : AxisWeight Q e o K L i D')
      (axis : ∀ P Q' : X → X → X → Prop, (∀ y, P v y o) → (∀ y, Q' v y o) →
        ((∀ y, P f y o) ∧ (∀ y, Q' f y o)) ∨ ((∀ y, P e y o) ∧ (∀ y, Q' e y o)))
      (agree : ∀ x, ∃ j, OuterReading Q e o D' (Φ u) x x j ∧ OuterReading Q e o D' (Ψ u) x x j) :
      Equivalent (Φ u) (Ψ u) := by
    have pu := ((select Φ).mp coupled).2 u
    have qu := ((select Ψ).mp other).2 u
    obtain ⟨left,_,l⟩ := particle_coupling_outer w kc lp two three select pd du wd pu
    obtain ⟨right,_,readRight⟩ := particle_coupling_outer w kc lp two three select pd du wd qu
    have blank {H' : X → X → Prop} (power : PowerSpace Q e o K r H') :
        ∀ y, OuterReading Q e o D' H' v y o := by
      intro y
      obtain ⟨n,hn⟩ := (particle_span w kc two three power.1 y).1
      exact ⟨o,n,dv,hn,am_zero_left⟩
    have diag : ∀ x z, OuterReading Q e o D' (Φ u) x x z ↔ OuterReading Q e o D' (Ψ u) x x z := by
      intro x z
      obtain ⟨j,lj,rj⟩ := agree x
      exact ⟨fun lz => particle_section_rows w kc (right.2.1 x) rj
          (particle_section_single w kc two three (left.2.1 x) lj lz),
        fun rz => particle_section_rows w kc (left.2.1 x) lj
          (particle_section_single w kc two three (right.2.1 x) rj rz)⟩
    have restore := particle_probe_diagonal w kc lp two three four select first second left right diag
    intro y z
    exact (l y z).symm.trans ((restore (axis _ _ (blank pu) (blank qu)) u y z).trans (readRight y z))
  have basis := particle_primitive_basis w
  refine particle_coupling_unique w kc two three select coupled other ?_ ?_
  · refine recover e f o F' pf ((first e e).mpr basis.2.1)
      ((first f o).mpr (ap_swap w basis.2.2.2 am_star_zero)) wf (fun _ _ l r => .inl ⟨l,r⟩) ?_
    intro x
    obtain ⟨i,_,fi,_,gi,_⟩ := parts x
    exact ⟨i,fi,gi⟩
  refine recover f e e G' pg ((second f e).mpr basis.2.2.1) ((second e o).mpr basis.2.2.2)
    wg (fun _ _ l r => .inr ⟨l,r⟩) ?_
  intro x
  obtain ⟨_,j,_,fj,_,gj⟩ := parts x
  exact ⟨j,fj,gj⟩

#print axioms particle_probe_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
