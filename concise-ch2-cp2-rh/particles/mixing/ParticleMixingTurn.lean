import ParticleSharedReturn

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

/-- Recover the two linear gains from the transverse action. -/
theorem particle_mixing_gains (w : rw_marked Q e o f M D₀ P)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (rs : Aligned Q e s)
    (carry : ∀ x z a b c, T' x z → FramePoint Q e o f x a b → am_mul Q e o s b c →
      FramePoint Q e o f z a c) :
    MotionGain Q e o T' F' e ∧ MotionGain Q e o T' G' s := by
  have both : ∀ x y, T' x y → ∃ a b c, ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e a ∧ ap_value Q e o y f c ∧ am_mul Q e o s b c := by
    intro x y xy
    obtain ⟨a,b,point⟩ := particle_frame_at w x
    obtain ⟨c,sb,_⟩ := am_total w rs b
    obtain ⟨_,_,_,cf,out⟩ := carry x y a b c xy point sb
    obtain ⟨ye,yf⟩ := ap_coordinates w out cf point.1
    obtain ⟨ra,_,_,bf,sum⟩ := point
    obtain ⟨xe,xf⟩ := ap_coordinates w sum bf ra
    exact ⟨a,b,c,xe,xf,ye,yf,sb⟩
  constructor
  · intro x y i j xy xi yj
    obtain ⟨a,_,_,xe,_,ye,_⟩ := both x y xy
    exact am_move w (am_one_left (x:=a)) am_refl
      (ap_unique w xe ((first x i).mp xi)) (ap_unique w ye ((first y j).mp yj))
  intro x y i j xy xi yj
  obtain ⟨_,_,_,_,xf,_,yf,sb⟩ := both x y xy
  exact am_move w sb am_refl (ap_unique w xf ((second x i).mp xi)) (ap_unique w yf ((second y j).mp yj))

/-- Composition of gains only requires that the reading be total.
    In particular the same proof works on the linear readings. -/
theorem particle_mixing_chain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K h H')
    (first : MotionGain Q e o R' H' a) (second : MotionGain Q e o S' H' D)
    (Da : am_mul Q e o D a A) :
    MotionGain Q e o (Chain R' S') H' A := by
  rintro x z i k ⟨y,xy,yz⟩ xi zk
  obtain ⟨j,yj⟩ := (particle_span w kc two three ph.1 y).1
  exact am_compose w Da (first x y i j xy xi yj) (second y z j k yz yj zk)

/-- Among all motions fixing the marked point, a nontrivial return
    after two applications forces a unique motion. -/
theorem particle_mixing_turn (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (neg : IntrinsicSum Q e g o)
    (pg : PowerSpace Q e o K e G') :
    let turn := fun (T' : X → X → Prop) =>
      TableAction K T' ∧ T' e e ∧ (∀ x y z, T' x y → T' y z → SameRow Q x z) ∧
      ¬ (∀ x y, T' x y → SameRow Q x y)
    ∃ T', turn T' ∧ TableAction L T' ∧
      (∀ U', turn U' → Equivalent U' T') ∧ MotionGain Q e o T' F' e ∧ MotionGain Q e o T' G' g ∧
      (∀ x z a b c, T' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
        FramePoint Q e o f z a c) := by
  intro turn
  have gg := sign_unit w neg
  have rg := ad_axis w gg
  obtain ⟨T',kt,lt,ee,carry⟩ := particle_transverse w kc lp (i:=g) ⟨g,an_self w neg,gg⟩
  obtain ⟨ft,gt⟩ := particle_mixing_gains w first second rg carry
  have ff := particle_mixing_chain w kc two three pg gt gt gg
  have basis := particle_primitive_basis w
  have gf := (second f e).mpr basis.2.2.1
  have back : ∀ x y z, T' x y → T' y z → SameRow Q x z := by
    intro x y z xy yz
    obtain ⟨a,xa⟩ := pair.1.1 x
    obtain ⟨b,xb⟩ := pair.2.1.1 x
    obtain ⟨c,yc⟩ := pair.1.1 y
    obtain ⟨d,zd⟩ := pair.1.1 z
    obtain ⟨l,zl⟩ := pair.2.1.1 z
    have ax := am_compose w am_one_left (ft _ _ _ _ xy xa yc) (ft _ _ _ _ yz yc zd)
    have bx := ff _ _ _ _ ⟨y,xy,yz⟩ xb zl
    exact frame_separates w basis
      (ap_compat w ((first x a).mp xa) am_refl am_refl (am_congr w am_one_left ax am_refl am_refl))
      ((first z d).mp zd)
      (ap_compat w ((second x b).mp xb) am_refl am_refl (am_congr w am_one_left bx am_refl am_refl))
      ((second z l).mp zl)
  have moved : ¬ ∀ x y, T' x y → SameRow Q x y := by
    intro still
    obtain ⟨u,fu⟩ := kt.total f
    have gu := (second u e).mpr (ap_compat w basis.2.2.1 (still _ _ fu) am_refl am_refl)
    have ge := am_congr w (am_one_right w rg) (gt f u e e fu gf gu) am_refl am_refl
    exact an_not_two w ((ag_rows w am_refl ge am_refl).mp neg)
  refine ⟨T',⟨kt,ee,back,moved⟩,lt,?_,ft,gt,carry⟩
  rintro U' ⟨ku,ue,twice,live⟩
  obtain ⟨s,⟨u,_,su⟩,act⟩ := particle_line_motion w kc lp ku ue
  have rs := ad_axis w su
  obtain ⟨fu,gu⟩ := particle_mixing_gains w first second rs act
  obtain ⟨q,ss,_⟩ := am_total w rs s
  obtain ⟨y,fy⟩ := ku.total f
  obtain ⟨z,yz⟩ := ku.total y
  have gz := (second z e).mpr (ap_compat w basis.2.2.1 (twice _ _ _ fy yz) am_refl am_refl)
  have qe := particle_mixing_chain w kc two three pg gu gu ss f z e e ⟨y,fy,yz⟩ gf gz
  have rq := am_closed w ss rs
  have eq := am_congr w (am_one_right w rq) qe am_refl am_refl
  rcases an_order_two w (am_move w ss am_refl am_refl eq) with es|opp
  · have identity := particle_shared_scalar w kc lp first second ku am_unit fu
      (fun x y a b xy xa yb => am_move w (gu _ _ _ _ xy xa yb) (am_rev es) am_refl am_refl)
    exact False.elim (live (fun x y xy => am_congr w am_one_left ((identity x y).mp xy) am_refl am_refl))
  exact particle_factor_unique w kc lp pair ku kt fu gu ft gt am_refl (an_unique w opp neg)

#print axioms particle_mixing_gains
#print axioms particle_mixing_chain
#print axioms particle_mixing_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
