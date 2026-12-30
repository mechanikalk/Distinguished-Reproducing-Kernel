import BZaAxis

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

/-- A retained prime is not a divisor of three, and the first
    three counts all fit in its scan. -/
theorem bza_three (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e g) :
    (¬ CountDvd Q e o p g) ∧ Within Q e o g p := by
  refine ⟨fun pg => keep (cd_trans w pg (bsr_three w hA hB mask two three)),?_⟩
  obtain ⟨_,⟨_,ee,_,ih⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨n,hn,np⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nn : ¬ SameRow Q n o := fun no =>
    hp.2.2.1 (am_rev ((rc_add_zero w no).mp (an_swap w np)))
  obtain ⟨r,hr,rn⟩ := (rc_cases hn).resolve_left nn
  have ur := an_swap w (az_rotate w rn two np)
  refine bcv_less w ⟨r,hr,?_,ur⟩ three
  intro ro
  exact keep (cd_move w ih (am_trans ((an_group w).single ee two)
    ((rc_add_zero w ro).mp ur)) am_refl)

/-- The zero-linear square bound gives the same fourth-power
    comparison since three is no greater than the retained prime. -/
theorem bza_axis_four (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (keep : ¬ CountDvd Q e o p h)
    (null : BVNull Q e o p A)
    (ab : BUCoeff Q e o A B h p a) (aa : am_mul Q e o a a b)
    (bb : am_mul Q e o b b v) (two : IntrinsicSum Q e e u)
    (three : IntrinsicSum Q u e g) (four : IntrinsicSum Q u u k)
    (twelve : am_mul Q e o k g q) (forty : am_mul Q e o k q z)
    (pp : am_mul Q e o p p i) (pi : am_mul Q e o p i c)
    (mp : am_mul Q e o z c m) : Within Q e o v m := by
  have grp := an_group w
  have gp := (bza_three w hA hB mask hp keep two three).2
  have hu := rc_succ (count_one w) two
  have hg := rc_succ hu three
  have hk := count_add w hu hu four
  have hq := count_mul w hk hg twelve
  have hz := count_mul w hk hq forty
  have hi := count_mul w hp.1 hp.1 pp
  have hb := whole_square w ((bu_reading w hA hB mask).1.2.1 p a hp.1 hp.2.1 ab) aa
  obtain ⟨d,six⟩ := grp.reversible.toProbeSum.total g g
  have ug := (ri_double w two).mpr six
  have du := aq_comm w ((ri_double w two).mpr (ad_right w grp four ug ug twelve))
    (cd_axis w (count_add w hg hg six))
  obtain ⟨t,ht,qp⟩ := cd_mul w hq hp.1
  have bound := bza_axis w hp hA hB mask keep null ab aa two three six du qp
  obtain ⟨_,_,bt⟩ := cd_mul w hb ht
  obtain ⟨_,_,tt⟩ := cd_mul w ht ht
  have first := within_trans w (be_mono w hb bound bb bt)
    (be_mono w ht bound (aq_comm w bt (cd_axis w ht)) tt)
  obtain ⟨_,_,qq⟩ := cd_mul w hq hq
  obtain ⟨_,_,zp⟩ := cd_mul w hz hp.1
  have zg := am_compose w (aq_comm w forty (cd_axis w hq)) twelve qq
  have last := be_mono w hi (be_mono w hz gp zg zp)
    (aq_comm w (aq_quad w qp qp qq pp tt) (cd_axis w hi))
    (aq_comm w (am_compose w zp pi mp) (cd_axis w hi))
  exact within_trans w first last

#print axioms bza_three
#print axioms bza_axis_four

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
