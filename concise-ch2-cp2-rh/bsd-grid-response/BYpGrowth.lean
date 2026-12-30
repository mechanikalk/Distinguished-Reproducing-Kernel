import BYpLift
import BYpPeak
import BYpBand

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

/-- The actual double total exceeds k in every [n,Rn] for k² ≤ n,
    at a position at most two steps before a power of this very prime. -/
def BYpGrowth (Q : X → X → Prop) (e o p : X) (G : X → X → Prop) (R : X) : Prop :=
  ∀ n k m, rc_count Q e o n → ¬ SameRow Q n o → rc_count Q e o k →
    am_mul Q e o k k m → Within Q e o m n →
      ∃ a u l j d, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o n a ∧
        BOTotal Q e o G a u ∧ ¬ Box Q e o u k ∧ am_mul Q e o R n l ∧
        rpow_at Q e o p j d ∧ Within Q e o d l ∧ Within Q e o a d ∧
          (SameRow Q a d ∨ IntrinsicSum Q a e d ∨
            ∃ b, IntrinsicSum Q a e b ∧ IntrinsicSum Q b e d)

theorem byp_growth (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (band : BYpBand Q e o p G) :
    ∃ r, rc_count Q e o r ∧ BYpGrowth Q e o p G r := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,hr,all⟩ := band
  obtain ⟨i,two⟩ := plus e e
  have hi := rc_succ (count_one w) two
  obtain ⟨j,hj,ii⟩ := cd_mul w hi hi
  have nj := aq_live w ii (ri_two_live w two) (ri_two_live w two)
  obtain ⟨q,hq,jj⟩ := cd_mul w hj hj
  obtain ⟨s,hs,rq⟩ := cd_mul w hr hq
  refine ⟨s,hs,?_⟩
  intro n k m hn nn hk kk mn
  obtain ⟨b,nb⟩ := plus n e
  obtain ⟨c,bc⟩ := plus b e
  obtain ⟨d,cd⟩ := plus c e
  obtain ⟨l,nl⟩ := plus n n
  obtain ⟨v,ll⟩ := plus l l
  have en := be_pos w hn nn
  have il := bds_harmonic_add w en en two nl
  have bl := bds_harmonic_add w (bo_inside w) en nb nl
  have bi := az_rotate w bc two cd
  have dv := bds_harmonic_add w bl il bi ll
  have jn := am_compose w ii ((ri_double w two).mpr nl) ((ri_double w two).mpr ll)
  have hv := count_mul w hj hn jn
  obtain ⟨t,ht,qt⟩ := cd_mul w hq hn
  have vt := be_mono w hv (be_pos w hj nj) (am_one_right w (cd_axis w hv))
    (aq_comm w (bhc_assoc w jj jn qt) (cd_axis w hv))
  obtain ⟨x,kx⟩ := plus k k
  obtain ⟨y,xy⟩ := plus x x
  have jk := am_compose w ii ((ri_double w two).mpr kx) ((ri_double w two).mpr xy)
  have hy := count_mul w hj hk jk
  obtain ⟨z,_,yy⟩ := cd_mul w hy hy
  have zt := be_mono w hq mn (aq_quad w jk jk jj kk yy) qt
  obtain ⟨i',a,L,X',pow,ta,rL,aL,hit,big⟩ := all t y z ht
    (aq_live w qt (aq_live w jj nj nj) nn) hy yy zt
  obtain ⟨g,u,hg,ng,ng',ga,near,orig,large⟩ :=
    byp_peak w data hk kx xy hn nb bc cd (within_trans w dv (within_trans w vt ta)) hit big
  exact ⟨g,u,L,i',a,hg,ng,ng',orig,large,am_compose w rq qt rL,pow,aL,ga,near⟩

theorem byp_all (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (two : IntrinsicSum Q e e t) (tp : Smaller Q e o t p)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ r, rc_count Q e o r ∧ BYpGrowth Q e o p G r := by
  have src := bu_data w (bu_law w hA hB hh)
  have init := byp_band w hA hB hh hp keep two tp
  obtain ⟨g,hg,_,tg⟩ := tp
  have pair := path (fun _ H => BOData Q e o H ∧ BYpBand Q e o p H)
    (fun _ _ => ⟨src,init⟩)
    (fun _ _ _ prev _ => ⟨bo_repeat_data w prev.1,byp_lift w prev.1 hp two ⟨g,hg,tg⟩ prev.2⟩)
  exact byp_growth w pair.1 pair.2

#print axioms BYpGrowth
#print axioms byp_growth
#print axioms byp_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
