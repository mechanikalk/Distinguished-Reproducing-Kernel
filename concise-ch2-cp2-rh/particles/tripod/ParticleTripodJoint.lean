import ParticleTripodClassify
import ParticleTripodReflect
import ParticleTripodOrbit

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

/-- The selected endpoint obeys twice its square equal to
    the negative unit. This uses both conjugacy and the norm. -/
theorem particle_tripod_equation (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (select : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
      PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
        ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
          ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) :
    ∀ H' c, CyclicAxis Q e o r t K x y z R' T' H' → H' e c →
      ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g := by
  intro H' c axis hit
  obtain ⟨ph,a,fit,b,star,opp,h,ab,rh⟩ := (select H').mp axis
  have ac := particle_section_single w kc two three ph.1 (particle_tripod_ends w kc ph fit).1 hit
  have ra := am_star_axis w star
  obtain ⟨i,aa,_⟩ := am_total w ra a
  have ih := ag_distrib w opp aa ab (am_zero_right w ra)
  obtain ⟨_,ri,_⟩ := am_total w (ad_axis w rh) i
  have back := ag_distrib w (an_swap w ih) rh ri (am_zero_right w (ad_axis w rh))
  exact ⟨i,am_move w aa ac ac am_refl,am_move w ri am_refl am_refl (an_unique w back neg)⟩

/-- Establish the two solutions, their joint symmetry, and the
    complete orbit test in one and the same marked frame. -/
theorem particle_tripod_joint (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (six : IntrinsicSum Q t t s)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (read : ∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' D' a →
      CyclicMean Q e o t x y z H' b → am_mul Q e o s a b)
    (pd : PowerSpace Q e o K r D') (fg : SectionProduct Q e o F' G' D')
    (fix : SectionMove R' D' D')
    (ck : TableAction K R') (cl : TableAction L R')
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ef : T' e f) (swap : ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e) (pin : Z' e f)
    (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (dx : D' x e) (dy : D' y e) (dz : D' z e) :
    (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
      PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
        ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
          ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) ∧
    (∀ H' c, CyclicAxis Q e o r t K x y z R' T' H' → H' e c →
      ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) ∧
    (∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
      ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
      CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
      PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
      PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
      U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
      (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') ∧
      ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
        (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
          FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V')) ∧
    (∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
    (∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
      PartnerRead Q e o Z' H' (SectionScale Q e o g H')) ∧
    ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
      Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t D') ∧
      (∃ V', SplitMotion Q K I' V') ∧ (∃ W', SplitMotion Q K J' W') ∧
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        (∀ x, SectionAdd Q (SectionScale Q e o a H')
          (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
        SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) ∧
      ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
      ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
      ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
      ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
        ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
        ColumnPair Q e o K r J' J' l) := by
  have select := particle_tripod_select w kc lp two three four neg mn fr gr aa bb
    first second six all read pd fg fix ck cl mixed ef swap rev cells pin
  obtain ⟨u,v,U',V',star,opp,nu,nv,dist,hu,hv,fu,fv,ue,uf,ve,vf,apart,only⟩ :=
    particle_tripod_classify w kc lp two three neg select
  have mirror := particle_tripod_reflect w kc lp two three neg hu.1 hv.1
    (am_star_axis w star) (am_star_axis w (am_star_rev w star)) opp fu fv
  exact ⟨select,particle_tripod_equation w kc two three neg select,
    ⟨u,v,U',V',star,opp,nu,nv,dist,hu,hv,fu,fv,ue,uf,ve,vf,apart,only,mirror⟩,
    particle_tripod_orbit w kc lp two three four neg ck dk cl back xy xz unique
      pd dx dy dz six all read fix select⟩

#print axioms particle_tripod_equation
#print axioms particle_tripod_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
