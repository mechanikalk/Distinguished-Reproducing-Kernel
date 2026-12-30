import ParticleRotationKernel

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


/-- Agreement on a spanning triple permits one common sign on the
    whole motion, including every input where one reading vanishes. -/
theorem particle_rotation_lift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o)
    (criterion : ∀ T', TableAction K T' →
      (SectionMove T' H' H' ∧ SectionMove T' I' I' ∧ SectionMove T' J' J' ↔
        ∃ a, am_mul Q e o a a e ∧ Equivalent T' (am_mul Q e o a))) :
    ∀ T' V', TableAction K T' → TableAction K V' →
    ((∀ x y z, T' x y → V' x z → ∀ t,
      (H' y t ↔ H' z t) ∧ (I' y t ↔ I' z t) ∧ (J' y t ↔ J' z t)) ↔
      Equivalent T' V' ∨ Equivalent V' (Chain T' (am_mul Q e o g))) := by
  intro T' V' kt kv
  have kr := action_chain (hs_action_reverse kt) kv
  have lift := criterion _ kr
  constructor
  · intro both
    obtain ⟨a,aa,eq⟩ := lift.mp
      ⟨by rintro y z ⟨x,xy,xz⟩ t; exact (both x y z xy xz t).1,
       by rintro y z ⟨x,xy,xz⟩ t; exact (both x y z xy xz t).2.1,
       by rintro y z ⟨x,xy,xz⟩ t; exact (both x y z xy xz t).2.2⟩
    rcases an_order_two w aa with ea|opp
    · have same : ∀ x y z, T' x y → V' x z → SameRow Q y z :=
        fun x y z xy xz => am_congr w am_one_left ((eq y z).mp ⟨x,xy,xz⟩) ea am_refl
      left
      intro x y
      constructor
      · intro xy
        obtain ⟨z,xz⟩ := kv.total x
        exact kv.respects am_refl ((hs_point_rows w kc lp z y).2.mp (am_rev (same x y z xy xz))) xz
      intro xy
      obtain ⟨z,xz⟩ := kt.total x
      exact kt.respects am_refl ((hs_point_rows w kc lp z y).2.mp (same x z y xz xy)) xz
    right
    have ag := an_unique w opp neg
    intro x z
    constructor
    · intro xz
      obtain ⟨y,xy⟩ := kt.total x
      exact ⟨y,xy,am_move w ((eq y z).mp ⟨x,xy,xz⟩) ag am_refl am_refl⟩
    rintro ⟨y,xy,gy⟩
    obtain ⟨u,xu⟩ := kv.total x
    have uz := am_congr w ((eq y u).mp ⟨x,xy,xu⟩) gy ag am_refl
    exact kv.respects am_refl ((hs_point_rows w kc lp u z).2.mp uz) xu
  have useSign : ∀ a, am_mul Q e o a a e →
      (∀ x y z, T' x y → V' x z → am_mul Q e o a y z) →
      ∀ x y z, T' x y → V' x z → ∀ t,
      (H' y t ↔ H' z t) ∧ (I' y t ↔ I' z t) ∧ (J' y t ↔ J' z t) := by
    intro a aa same
    have eq : Equivalent (Chain (Reverse T') V') (am_mul Q e o a) := by
      intro y z
      constructor
      · rintro ⟨x,xy,xz⟩
        exact same x y z xy xz
      intro az
      obtain ⟨x,xy⟩ := kt.onto y
      obtain ⟨u,xu⟩ := kv.total x
      have uz := am_congr w (same x y u xy xu) az am_refl am_refl
      exact ⟨x,xy,kv.respects am_refl ((hs_point_rows w kc lp u z).2.mp uz) xu⟩
    obtain ⟨mh,mi,mj⟩ := lift.mpr ⟨a,aa,eq⟩
    intro x y z xy xz t
    have yz : Chain (Reverse T') V' y z := ⟨x,xy,xz⟩
    exact ⟨mh yz t,mi yz t,mj yz t⟩
  rintro (eq|eq)
  · apply useSign e am_one_left
    intro x y z xy xz
    exact am_move w am_one_left am_refl am_refl
      ((hs_action_linear w kc lp kv).2.1 ((eq x y).mp xy) xz)
  apply useSign g (sign_unit w neg)
  intro x y z xy xz
  obtain ⟨u,xu,gu⟩ := (eq x z).mp xz
  exact am_move w gu am_refl ((hs_action_linear w kc lp kt).2.1 xu xy) am_refl

/-- Both signs actually occur, and the two lifts differ already at
    an input carried to the unit. -/
theorem particle_rotation_opposite (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o) (kt : TableAction K T') :
    TableAction K (Chain T' (am_mul Q e o g)) ∧ TableAction L (Chain T' (am_mul Q e o g)) ∧
      ¬ Equivalent T' (Chain T' (am_mul Q e o g)) := by
  have gg := sign_unit w neg
  have kg := (hs_phase_central w kc lp (an_self w neg) gg
    (R:=am_mul Q e o g) (fun _ _ => Iff.rfl)).1
  have act := action_chain kt kg
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  refine ⟨act,(hs_same_group sol _).2.mp act,?_⟩
  intro eq
  obtain ⟨x,xe⟩ := kt.onto e
  have xg := (eq x g).mpr ⟨e,xe,am_one_right w (ad_axis w gg)⟩
  have ge := (hs_action_linear w kc lp kt).2.1 xg xe
  exact an_not_two w ((ag_rows w am_refl ge am_refl).mp neg)

#print axioms particle_rotation_lift
#print axioms particle_rotation_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
