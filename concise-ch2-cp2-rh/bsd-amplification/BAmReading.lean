import BAmColumn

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

/-- A difference read at two primes and their squares on a single
    layer. The definition uses only second differences of the total.
    No depth or expected value of the multiplier is supplied. -/
def BAmReading (Q : X → X → Prop) (e o : X) (G : X → X → Prop)
    (d p r g : X) : Prop :=
  ∃ l m, am_mul Q e o d d l ∧ am_mul Q e o p p m ∧
    ∃ b x y a z,
      BGdJump Q e o (BOTotal Q e o G) d b ∧ BGdJump Q e o (BOTotal Q e o G) l r ∧
      BGdJump Q e o (BOTotal Q e o G) p x ∧ BGdJump Q e o (BOTotal Q e o G) m y ∧
      IntrinsicSum Q a b x ∧ am_mul Q e o a x z ∧ IntrinsicSum Q y g z

/-- The same recovery from three endpoints works at the square.
    Its index is neither zero nor one. -/
theorem bam_square (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (pp : am_mul Q e o p p m) (my : G m y) :
    BGdJump Q e o (BOTotal Q e o G) m z ↔ SameRow Q y z := by
  have ne : ¬ SameRow Q m e := fun me => hp.2.2.1
    (factor_one w hp.1 hp.1 (am_move w pp am_refl am_refl me)).1
  exact bin_jump_iff w data (count_mul w hp.1 hp.1 pp) (aq_live w pp hp.2.1 hp.2.1) ne my

/-- A single omitted prime supplies the correction for every retained
    prime. Both outputs are forced up to row agreement. -/
theorem bam_reading (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h))
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : CountPrime Q e o d) (cut : CountDvd Q e o d h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h) :
    BAmReading Q e o G d p r g ↔
      BOTotal Q e o (BAOnes Q e) i r ∧ IntrinsicSum Q g r p := by
  have grp := an_group w
  have src := bu_data w law
  have data := (bo_layer w src path).2
  obtain ⟨a,pa⟩ := src.1 p hp.1 hp.2.1
  have ra := am_star_axis w (whole_real w (src.2.1 p a hp.1 hp.2.1 pa))
  obtain ⟨b,db⟩ := data.1 d hd.1 hd.2.1
  obtain ⟨x,px⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨z,ax,_⟩ := am_total w ra x
  constructor
  · rintro ⟨l,m,dd,pp,B₀,X₀,Y₀,A₀,Z₀,jd,jl,jp,jm,AB,AX,Yg⟩
    obtain ⟨s,ls⟩ := data.1 l (count_mul w hd.1 hd.1 dd) (aq_live w dd hd.2.1 hd.2.1)
    obtain ⟨y,my⟩ := data.1 m (count_mul w hp.1 hp.1 pp) (aq_live w pp hp.2.1 hp.2.1)
    obtain ⟨_,_,tri,ab,t,zs,yp⟩ := bam_column w law path hd cut hp keep dd pp pa b s x y z db ls px my ax
    have bB := (bgd_jump w data hd db).mp jd
    have xX := (bgd_jump w data hp px).mp jp
    have sr := (bam_square w data hd dd ls).mp jl
    have yY := (bam_square w data hp pp my).mp jm
    have aA := grp.cancel (an_swap w ((ag_rows w am_refl bB xX).mp ab)) (an_swap w AB) am_refl
    have zZ := am_congr w ax AX aA xX
    have yg := (ag_rows w (am_rev yY) am_refl (am_rev zZ)).mp Yg
    obtain ⟨v,gr⟩ := grp.reversible.toProbeSum.total g r
    have vp := grp.cancel (az_rotate w yg gr ((ag_rows w am_refl sr am_refl).mp zs)) yp am_refl
    exact ⟨ba_fold_move w tri sr,(ag_rows w am_refl am_refl vp).mp gr⟩
  rintro ⟨total,gr⟩
  obtain ⟨l,hl,dd⟩ := cd_mul w hd.1 hd.1
  obtain ⟨m,hm,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨s,ls⟩ := data.1 l hl (aq_live w dd hd.2.1 hd.2.1)
  obtain ⟨y,my⟩ := data.1 m hm (aq_live w pp hp.2.1 hp.2.1)
  obtain ⟨_,_,tri,ab,t,zs,yp⟩ := bam_column w law path hd cut hp keep dd pp pa b s x y z db ls px my ax
  have sr := bk_same w (bo_sum_data w (ba_ones w)) tri total
  obtain ⟨v,yg⟩ := grp.reversible.toProbeSum.total y g
  obtain ⟨u,vr⟩ := grp.reversible.toProbeSum.total v r
  have ut := grp.single (az_rotate w yg gr vr) yp
  have vz := grp.cancel (an_swap w vr)
    (an_swap w ((ag_rows w am_refl sr am_refl).mp zs)) ut
  exact ⟨l,m,dd,pp,b,x,y,a,z,(bgd_jump w data hd db).mpr am_refl,
    (bam_square w data hd dd ls).mpr sr,(bgd_jump w data hp px).mpr am_refl,
    (bam_square w data hp pp my).mpr am_refl,ab,ax,(ag_rows w am_refl am_refl vz).mp yg⟩

#print axioms BAmReading
#print axioms bam_square
#print axioms bam_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
