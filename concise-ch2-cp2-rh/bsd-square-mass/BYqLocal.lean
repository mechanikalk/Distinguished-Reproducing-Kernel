import BYqCross
import BYqCost
import BYqHyper

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B h g θ ι κ μ ν ξ ρ : X}

/-- The adjacent magnitudes at c and p c give a scaled lower bound for p c.
    Both cases use the prime coefficient of the given row. -/
theorem byq_local (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (power : rpow_at Q e o p i c) (pc : am_mul Q e o p c b)
    (hl : rc_count Q e o l) (hk : rc_count Q e o k)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d ρ)
    (uu : am_mul Q e o u u r) (vv : am_mul Q e o v v s)
    (lu : am_mul Q e o l r j) (lv : am_mul Q e o l s ξ)
    (pk : am_mul Q e o p k g)
    (first : Within Q e o g j) (second : Within Q e o k ξ)
    (hitx : BSmSize Q e o (BUCoeff Q e o A B h) c x)
    (hity : BSmSize Q e o (BUCoeff Q e o A B h) b y)
    (xu : am_mul Q e o x u θ) (yv : am_mul Q e o y v ι) (sum : IntrinsicSum Q θ ι z)
    (zz : am_mul Q e o z z κ) (lz : am_mul Q e o l κ μ) (bk : am_mul Q e o b k ν) :
    Within Q e o ν μ := by
  have law := bu_law w hA hB hh
  have hc := bmo_count w hp.1 power
  have hb := count_mul w hp.1 hc pc
  obtain ⟨a,hita⟩ := (bmag_size_data w (bu_data w law)).1 p hp.1 hp.2.1
  obtain ⟨m,hm,aa⟩ := cd_mul w hita.1 hita.1
  have hd := rc_succ (count_one w) two
  obtain ⟨t,ht,fp⟩ := cd_mul w (count_mul w hd hd four) hp.1
  obtain ⟨α,hα,xx⟩ := cd_mul w hitx.1 hitx.1
  obtain ⟨q,hq,small|large⟩ := rc_distance w hm ht
  · have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨β,_,yy⟩ := cd_mul w hity.1 hity.1
    obtain ⟨γ,_,px⟩ := cd_mul w hp.1 hα
    obtain ⟨δ,hδ,xy⟩ := cd_mul w hitx.1 hity.1
    obtain ⟨η,_,ax⟩ := cd_mul w hita.1 hδ
    obtain ⟨D₀,add⟩ := plus γ β
    obtain ⟨n,mix⟩ := plus D₀ η
    have cost := byq_cost w hp keep hA hB hh power pc hita hitx hity xx yy px xy ax add mix
    exact byq_expand w hl hk hp.1 hu hv hita.1 hitx.1 hity.1 hb two four uu vv lu lv pk aa fp
      first second ⟨q,hq,small⟩ xx yy px xy ax add mix cost xu yv sum zz lz bk
  -- For a² ≥ 4p already c ≤ x², so c (p k) ≤ x² (l u²).
  obtain ⟨_,u₀,pu,us⟩ := hita
  obtain ⟨hx,v₀,cv,vs⟩ := hitx
  have ca := byq_hyper w law hp keep pu (byq_cost_sq w us aa) two four fp
    ⟨q,hq,large⟩ power cv (byq_cost_sq w vs xx)
  have hr := count_mul w hu hu uu
  have hj := count_mul w hl hr lu
  obtain ⟨T₀,_,αr⟩ := cd_mul w hα hr
  obtain ⟨T₁,_,αj⟩ := cd_mul w hα hj
  have cg := bhc_assoc w (aq_comm w pc (cd_axis w hc)) pk bk
  have upper := bmo_mul w hc hj ca first cg αj
  have hθ := count_mul w hx hu xu
  have hι := count_mul w hity.1 hv yv
  have le := be_both w hθ (count_add w hθ hι sum) ⟨ι,hι,sum⟩ (rr_square_product w xx uu xu αr) zz
  exact within_trans w upper (be_mono w hl le (packet_commute w αr lu αj) lz)

#print axioms byq_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
