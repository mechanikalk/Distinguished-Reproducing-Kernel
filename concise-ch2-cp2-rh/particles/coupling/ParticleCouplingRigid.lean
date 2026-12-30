import ParticleCouplingCompare
import ParticleCouplingScalar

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

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- If only the second input moves, preservation of all diagonal
    equalities permits precisely the unit scalars. Every quadratic
    then has the same gain. -/
theorem particle_coupling_rigid (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pair : PairResolution Q e o F' G')
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (fx : F' x e) (gx : G' x e)
    (wf : AxisWeight Q e o K L o F') (wg : AxisWeight Q e o K L e G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B') (pc : PowerSpace Q e o K r C')
    (pu : PowerSpace Q e o K t U') (pv : PowerSpace Q e o K t V')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (gg : SectionProduct Q e o G' G' C') (fb : SectionProduct Q e o F' B' U')
    (fc : SectionProduct Q e o F' C' V') (ga : SectionProduct Q e o G' A' U')
    (gb : SectionProduct Q e o G' B' V') :
    ∀ R', (TableAction K R' ∧ PreservesDiagonal Q e o t K R' ↔
      ∃ s, NormAt Q e o s e ∧ Equivalent R' (am_mul Q e o s)) ∧
      (TableAction K R' → PreservesDiagonal Q e o t K R' →
        ∃ q, ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o R' H' q) := by
  intro R'
  have force : TableAction K R' → PreservesDiagonal Q e o t K R' →
      ∃ s, NormAt Q e o s e ∧ Equivalent R' (am_mul Q e o s) := by
    intro ck respect
    have eq1 := particle_coupling_compare w kc lp two three select pf pg fx gx wf wg pb pa pu fb ga respect
    have eq2 := particle_coupling_compare w kc lp two three select pf pg fx gx wf wg pc pb pv fc gb respect
    exact particle_coupling_scalar w kc lp two three pair first second pf pg pa pb pc
      ff fg gg fx gx ck eq1 eq2
  constructor
  · refine ⟨fun h => force h.1 h.2,?_⟩
    rintro ⟨s,⟨a,star,sa⟩,eq⟩
    obtain ⟨_,ss,_⟩ := am_total w (ad_axis w sa) s
    exact ⟨(hs_phase_central w kc lp star sa eq).1,
      (particle_coupling_transport w kc two three select eq ss).1⟩
  intro ck respect
  obtain ⟨s,⟨_,_,sa⟩,eq⟩ := force ck respect
  obtain ⟨q,ss,_⟩ := am_total w (ad_axis w sa) s
  exact ⟨q,(particle_coupling_transport w kc two three select eq ss).2⟩

#print axioms particle_coupling_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
