import BWsHarmonic
import BWsClear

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

/-- Write b = 4s² and g = (b+2)s. At n = 2(sx)² the harmonic
    sum through n plus any allowance c paid through x is strictly
    below g times the first sum. The two clearings satisfy r = sl. -/
theorem bws_gap (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (sx : am_mul Q e o s x i) (ii : am_mul Q e o i i m) (mn : IntrinsicSum Q m m n)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (sl : am_mul Q e o s l r)
    (cover : BACovers Q e o x l) (all : BACovers Q e o n r)
    (left : BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o x u)
    (right : BOScan Q e o (BNpPart Q e o (BAOnes Q e) r) o n v)
    (ss : am_mul Q e o s s d) (dd : IntrinsicSum Q d d a) (aa : IntrinsicSum Q a a b)
    (bj : IntrinsicSum Q b e j) (jk : IntrinsicSum Q j e k) (ks : am_mul Q e o k s g)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (gu : am_mul Q e o g u h)
    (cl : am_mul Q e o c l y) (yu : Within Q e o y u)
    (cr : am_mul Q e o c r z) (vz : IntrinsicSum Q v z t) :
    ¬ Within Q e o h t := by
  have hd := count_mul w hs hs ss
  have ha := count_add w hd hd dd
  have hb := count_add w ha ha aa
  have hr := count_mul w hs hl sl
  obtain ⟨p,mid⟩ := bo_exists w (bnp_part w (ba_ones w) hr) (rc_null am_refl) hx
  have su := bws_scale w hx hs ns hl nl cover sl left mid
  have hp := count_mul w hs hu su
  have np := aq_live w su ns nu
  obtain ⟨q,_,bp⟩ := cd_mul w hb hp
  obtain ⟨f',_,jp⟩ := cd_mul w (rc_succ hb bj) hp
  have kp := bhc_assoc w ks su gu
  have qp := ad_right w (an_group w) bj bp am_one_left jp
  have fp := ad_right w (an_group w) jk jp am_one_left kp
  have vq := bws_harmonic w hs ns hx nx sx ii mn hr all mid right ss dd aa bp
  have zp := be_mono w hs yu (packet_commute w cl sl cr) su
  exact fun ht => read_no_back w ⟨p,hp,np,fp⟩
    (within_trans w ht (bds_harmonic_add w vq zp vz qp))

#print axioms bws_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
