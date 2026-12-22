import ParticleMixingBasis
import ParticleMixingOpposite
import ParticleMixingPull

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

/-- The action selects a unique coefficient row at every exact
    triple. The resulting second graph is exact in a different cycle. -/
theorem particle_mixing_cycle (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e q) (neg : IntrinsicSum Q e g o)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R') (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (onto : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ U', PowerSpace Q e o K r U' ∧ U' x a ∧ U' y b ∧ U' z c)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (rl : Aligned Q e l) (rp : Aligned Q e p)
    (middle : Blend Q e o e e e o p l p o e)
    (side : Blend Q e o m e n o p l p o g)
    (other : Blend Q e o n e m o p l p o g)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (high : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o G' H' x) H')
    (kt : TableAction K T') (lt : TableAction L T')
    (carry : ∀ x z a b c, T' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
      FramePoint Q e o f z a c)
    (ft : MotionGain Q e o T' F' e) (gt : MotionGain Q e o T' G' g)
    (Z : X) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    let sameCube := fun (H' C' : X → X → Prop) =>
      ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    let basis := fun (H' I' J' : X → X → Prop) =>
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
      ∀ D', PowerSpace Q e o K r D' →
        ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
          ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
            SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
    (∀ H', PowerSpace Q e o K r H' → ∃ I' J', cycle H' I' J') →
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      basis H' I' J' ∧
      let U' := mix H' I' J' l p p
      exactGraph U' ∧ ¬ sameCube H' U' ∧
      (∀ i, H' e i → ∃ u, U' e u ∧ IntrinsicSum Q i u o) ∧
      carries T' F' (SectionScale Q e o g U') F' H' ∧ carries T' G' U' G' H' ∧
      ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        carries T' G' (mix H' I' J' a b c) G' H' →
        SameRow Q a l ∧ SameRow Q b p ∧ SameRow Q c p) := by
  intro cycle read exactGraph sameCube carries mix basis cycles equation H' I' J' orbit hit
  obtain ⟨i,j,k,ei,fk,hj,jz,ik,size⟩ := (equation H' I' J' orbit).mp hit
  have live : ¬ SameRow Q i o := by
    obtain ⟨_,_,norm,tn,rh⟩ := size
    intro io
    exact am_one_live w ((am_zero w rh).mpr
      (.inr ((am_zero w tn).mpr (.inr ((norm_zero w norm).mpr io)))))
  have lj : ¬ SameRow Q j o := fun jo => am_one_live w ((am_zero w jz).mpr (.inl jo))
  have lk : ¬ SameRow Q k o := by
    intro ko
    have oi := am_star_congr w (am_star_rev w ik) am_star_zero ko
    exact live oi
  have ri := am_star_axis w ik
  have rj := ad_axis w jz
  have rk := am_star_axis w (am_star_rev w ik)
  have rm := ad_axis w mm
  have rn := ad_axis w nn
  obtain ⟨A,mi,_⟩ := am_total w rm i
  obtain ⟨B,ni,_⟩ := am_total w rn i
  obtain ⟨C,nk,_⟩ := am_total w rn k
  obtain ⟨D,mk,_⟩ := am_total w rm k
  obtain ⟨ph,pi,pj,ih,ji,_⟩ := orbit
  have fh := particle_shared_fit w kc two three mixed ph ei fk hj
  have fi := particle_rephase_fit w first second kr ab fr gr aa bb mi nk fh ih
  have fj := particle_rephase_fit w first second kr ab fr gr aa bb
    (particle_reassociate w mm mi ni) (particle_reassociate w nn nk mk) fi ji
  have h := (particle_block_chart w (d:=o)).2.1 fh
  have s := (particle_block_chart w (d:=o)).2.1 fi
  have u := (particle_block_chart w (d:=o)).2.1 fj
  have span := particle_mixing_basis w kc lp two three four row left right unique onto
    ph pi pj h s u mi ni nk mk ri rj rk live lj lk
  refine ⟨span,?_⟩
  intro U'
  have rg := ad_axis w (sign_unit w neg)
  obtain ⟨R,gi,_⟩ := am_total w rg i
  obtain ⟨T,gk,_⟩ := am_total w rg k
  obtain ⟨pu,cu⟩ := particle_mixing_measured w kc lp two three row left right ph pi pj h s u mi ni nk mk ri rj rk
    rl rp middle side other gi gk
  obtain ⟨eu,good⟩ := particle_mixing_opposite w kc two three mixed neg gi gk jz ik size pu cu
    R' cycles equation
  have mv : SectionMove T' (SectionScale Q e o g U') H' := by
    intro x y xy
    exact particle_mixing_pull w kc lp two three four neg kt lt carry ph pu h cu gi gk xy
  obtain ⟨low,upper⟩ := particle_mixing_signs w kc two three neg pf pg ft gt mv
  refine ⟨good,particle_mixing_separate w kc two three neg ph pu ei eu live gi,?_,low,upper,?_⟩
  · intro a ea
    have ia := particle_section_single w kc two three ph.1 ei ea
    exact ⟨R,eu,(ag_rows w ia am_refl am_refl).mp ((an_left w neg).mp gi)⟩
  intro d v c rd rv rc same
  obtain ⟨x',xx'⟩ := kt.total x
  have pm := span.1 d v c rd rv rc
  have eq : Equivalent (mix H' I' J' d v c) U' := by
    intro y z
    obtain ⟨y',yy'⟩ := kt.total y
    exact (high _ pm y z).symm.trans ((same x x' y y' xx' yy' z).trans
      ((upper x x' y y' xx' yy' z).symm.trans (high _ pu y z)))
  obtain ⟨_,_,_,_,_,_,_,only⟩ := span.2 _ pu
  obtain ⟨ad,bv,cc⟩ := only d v c rd rv rc eq
  obtain ⟨al,bp,cp⟩ := only l p p rl rp rp (fun _ _ => Iff.rfl)
  exact ⟨am_trans (am_rev ad) al,am_trans (am_rev bv) bp,am_trans (am_rev cc) cp⟩

#print axioms particle_mixing_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
