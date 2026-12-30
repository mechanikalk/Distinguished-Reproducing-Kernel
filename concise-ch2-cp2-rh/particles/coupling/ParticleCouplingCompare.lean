import ParticleCouplingWeight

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

/-- Moving only the second argument must preserve all previously
    observed diagonal equalities if it is to act on the diagonal data. -/
def PreservesDiagonal (Q : X → X → Prop) (e o t : X) (K : X → X → X → Prop)
    (R' : X → X → Prop) : Prop :=
  ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
      (∀ x z, Φ x x z ↔ Ψ x x z) → ∀ x y, R' x y → ∀ z, Φ x y z ↔ Ψ x y z

/-- The same product at one input gives equivalent diagonals. -/
theorem particle_coupling_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K e F') (ph : PowerSpace Q e o K r H')
    (pd : PowerSpace Q e o K t D') (prod : SectionProduct Q e o F' H' D') :
    ∀ x z, OuterReading Q e o F' H' x x z ↔ D' x z := by
  intro x z
  constructor
  · rintro ⟨a,b,fa,hb,ab⟩
    obtain ⟨d,dd⟩ := (particle_span w kc two three pd.1 x).1
    exact particle_section_rows w kc pd.1 dd
      (am_congr w (prod x a b d fa hb dd) ab am_refl am_refl)
  intro dz
  obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨b,hb⟩ := (particle_span w kc two three ph.1 x).1
  exact ⟨a,b,fa,hb,prod x a b z fa hb dz⟩

theorem particle_coupling_compare (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (fx : F' x e) (gx : G' x e)
    (wf : AxisWeight Q e o K L o F') (wg : AxisWeight Q e o K L e G')
    (ph : PowerSpace Q e o K r H') (pj : PowerSpace Q e o K r J')
    (pd : PowerSpace Q e o K t D')
    (fh : SectionProduct Q e o F' H' D') (gj : SectionProduct Q e o G' J' D')
    (respect : PreservesDiagonal Q e o t K R') :
    ∀ x y a b u v z, R' x y → F' x a → G' x b → H' y u → J' y v →
      am_mul Q e o a u z → am_mul Q e o b v z := by
  have one := (particle_coupling_outer w kc lp two three select pf fx wf ph).1
  have two' := (particle_coupling_outer w kc lp two three select pg gx wg pj).1
  have left := particle_coupling_product w kc two three pf ph pd fh
  have right := particle_coupling_product w kc two three pg pj pd gj
  have same := respect _ _ one two' (fun x z => (left x z).trans (right x z).symm)
  intro x y a b u v z xy fa gb hu jv az
  obtain ⟨c,d,gc,jd,cd⟩ := (same x y xy z).mp ⟨a,u,fa,hu,az⟩
  exact am_move w cd (particle_section_single w kc two three pg.1 gc gb)
    (particle_section_single w kc two three pj.1 jd jv) am_refl

/-- A scalar multiplies each second slice by its square and hence
    transports diagonal agreement. -/
theorem particle_coupling_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x))) (eq : Equivalent R' (am_mul Q e o s))
    (ss : am_mul Q e o s s q) :
    PreservesDiagonal Q e o t K R' ∧
      ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o R' H' q := by
  have all : ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o R' H' q :=
    fun _ ph => particle_joint_scalar_gain w kc two three eq ph
      (rpow_succ (rpow_one w (ad_axis w ss)) two ss)
  refine ⟨?_,all⟩
  intro Φ Ψ left right same x y xy z
  have ph := ((select Φ).mp left).2 x
  have pj := ((select Ψ).mp right).2 x
  obtain ⟨a,fa⟩ := (particle_span w kc two three ph.1 x).1
  obtain ⟨b,fb⟩ := (particle_span w kc two three ph.1 y).1
  obtain ⟨c,gc⟩ := (particle_span w kc two three pj.1 y).1
  have ab := all _ ph x y a b xy fa fb
  have ac := all _ pj x y a c xy ((same x a).mp fa) gc
  have bc := am_congr w ab ac am_refl am_refl
  exact ⟨fun fz => particle_section_rows w kc pj.1 gc
    (am_trans (am_rev bc) (particle_section_single w kc two three ph.1 fb fz)),
    fun gz => particle_section_rows w kc ph.1 fb
      (am_trans bc (particle_section_single w kc two three pj.1 gc gz))⟩

#print axioms PreservesDiagonal
#print axioms particle_coupling_product
#print axioms particle_coupling_compare
#print axioms particle_coupling_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
