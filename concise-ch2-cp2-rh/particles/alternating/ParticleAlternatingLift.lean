import ParticleAlternatingFactor
import ParticleAlternatingArea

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

/-- Compare the entire two-input response with area times the reading at
    the second point. No choice of an area inverse at coincident points. -/
def AreaProduct (Q : X → X → Prop) (e o f : X) (Φ : X → X → X → Prop)
    (Z' : X → X → Prop) : Prop :=
  ∀ x y a b z, wa Q e f o x y a → Z' y b → (Φ x y z ↔ am_mul Q e o a b z)

theorem particle_alternating_zero (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pz : PowerSpace Q e o K e Z') (hit : Z' y b) (yo : SameRow Q y o) :
    SameRow Q b o := by
  obtain ⟨v,label⟩ := (particle_primitive_label w kc two three).mp pz
  exact ap_unique w (ap_compat w ((label y b).mp hit) yo am_refl am_refl) (ap_zero w v)

/-- A nonzero second input has a complementary first input. At the
    exceptional input the linear section already vanishes. -/
theorem particle_alternating_injective (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pz : PowerSpace Q e o K e Z') (pw : PowerSpace Q e o K e W')
    (az : AreaProduct Q e o f Φ Z') (aw : AreaProduct Q e o f Φ W') :
    Equivalent Z' W' := by
  intro y b
  have single : ∀ a c, Z' y a → W' y c → SameRow Q a c := by
    intro a c za wc
    rcases ro_cases w y with yo|ny
    · exact am_trans (particle_alternating_zero w kc two three pz za yo)
        (am_rev (particle_alternating_zero w kc two three pw wc yo))
    obtain ⟨x,d,xy,nd⟩ := particle_alternating_live w ny
    obtain ⟨u,da,_⟩ := am_total w (wa_aligned w xy) a
    have dc := (aw x y d c u xy wc).mp ((az x y d a u xy za).mpr da)
    exact (am_cancel w nd da dc).mpr am_refl
  obtain ⟨a,za⟩ := (particle_span w kc two three pz.1 y).1
  obtain ⟨c,wc⟩ := (particle_span w kc two three pw.1 y).1
  exact ⟨fun zb => particle_section_rows w kc pw.1 wc (am_rev (single b c zb wc)),
    fun wb => particle_section_rows w kc pz.1 za (single a b za wb)⟩

/-- Every linear section occurs. The constructed response passes the
    original slice and simultaneous motion tests, even at zero area. -/
theorem particle_alternating_lift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (pz : PowerSpace Q e o K e Z') :
    ∃ Φ, Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧ AreaProduct Q e o f Φ Z' ∧
      ∀ Ψ, AreaProduct Q e o f Ψ Z' → ∀ x, Equivalent (Φ x) (Ψ x) := by
  have pf := (particle_primitive_label w kc two three).mpr ⟨e,first⟩
  have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
  obtain ⟨H',ph,gz⟩ := particle_product_make w kc two three pg pz
  obtain ⟨J',pj,fz⟩ := particle_product_make w kc two three pf pz
  have gg := sign_unit w neg
  have pb := (particle_power_space w kc lp r).2.1.1 g _ (ad_axis w gg) pj
  let Φ := CrossEvaluation Q e o F' G' H' (SectionScale Q e o g J')
  obtain ⟨test,left,right⟩ := particle_coupling_realize w kc lp two three select first second ph pb
  have law : AreaProduct Q e o f Φ Z' := by
    apply particle_alternating_factor w kc lp two three select first second neg test pz
    · exact fun x a b c ga zb pc => gz x a b c ga zb ((left x c).mp pc)
    rintro x a b c fa zb ⟨v,pv,gv⟩
    obtain ⟨i,ji,gi⟩ := (right x v).mp pv
    exact am_move w (fz x a b i fa zb ji) am_refl am_refl (am_assoc w gg gi am_one_left gv)
  refine ⟨Φ,test,?_,law,?_⟩
  · intro x
    obtain ⟨b,zb⟩ := (particle_span w kc two three pz.1 x).1
    exact (law x x o b o (wa_self w x) zb).mpr am_zero_left
  intro Ψ other x y z
  obtain ⟨a,xy⟩ := wa_total w x y
  obtain ⟨b,zb⟩ := (particle_span w kc two three pz.1 y).1
  exact (law x y a b z xy zb).trans (other x y a b z xy zb).symm

theorem particle_alternating_iff (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (test : Coupling Q e o t K Φ) :
    (∀ x, Φ x x o) ↔ ∃ Z', PowerSpace Q e o K e Z' ∧ AreaProduct Q e o f Φ Z' ∧
      ∀ W', PowerSpace Q e o K e W' → AreaProduct Q e o f Φ W' → Equivalent Z' W' := by
  constructor
  · intro diag
    obtain ⟨Z',pz,gz,fz,_⟩ :=
      (particle_coupling_hidden w kc lp two three select first second neg Φ test).mp diag
    have law := particle_alternating_factor w kc lp two three select first second neg test pz gz fz
    exact ⟨Z',pz,law,fun _ pw => particle_alternating_injective w kc two three pz pw law⟩
  rintro ⟨Z',pz,law,_⟩ x
  obtain ⟨b,zb⟩ := (particle_span w kc two three pz.1 x).1
  exact (law x x o b o (wa_self w x) zb).mpr am_zero_left

#print axioms AreaProduct
#print axioms particle_alternating_zero
#print axioms particle_alternating_injective
#print axioms particle_alternating_lift
#print axioms particle_alternating_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
