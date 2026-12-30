import BYpCover
import BVPower
import BHwWide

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

/-- At successive powers of the same prime, the difference of the new
    entries is the old entry. One of those two new entries must be large. -/
theorem byp_lift (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e t) (tp : Within Q e o t p) (band : BYpBand Q e o p G) :
    BYpBand Q e o p (BODiv Q e o G) := by
  obtain ⟨r,hr,prev⟩ := band
  obtain ⟨q,hq,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨s,hs,rq⟩ := cd_mul w hr hq
  refine ⟨s,hs,?_⟩
  intro n k m hn nn hk kk mn
  obtain ⟨l,hl,qn⟩ := cd_mul w hq hn
  have nl := aq_live w qn (aq_live w pp hp.2.1 hp.2.1) nn
  obtain ⟨b,hb,pk⟩ := cd_mul w hp.1 hk
  obtain ⟨c,_,bb⟩ := cd_mul w hb hb
  have cl := be_mono w hq mn (aq_quad w pk pk pp kk bb) qn
  obtain ⟨i,a,z,x,pow,la,rz,az,hit,big⟩ := prev l b c hl nl hb bb cl
  have sn := am_compose w rq qn rz
  obtain ⟨g,hg,pn⟩ := cd_mul w hp.1 hn
  have pg := be_mono w hp.1 (be_pos w hn nn) (am_one_right w (cd_axis w hp.1)) pn
  have ep := be_pos w hp.1 hp.2.1
  have ng := be_mono w hn ep (am_one_right w (cd_axis w hn)) (aq_comm w pn (cd_axis w hn))
  have gl := be_mono w hg ep (am_one_right w (cd_axis w hg))
    (aq_comm w (bhc_assoc w pp pn qn) (cd_axis w hg))
  have ga := within_trans w gl la
  have ha := bmo_count w hp.1 pow
  have na := bmo_live w hp.2.1 pow
  have out := bo_repeat_data w data
  obtain ⟨y,ay⟩ := out.1 a ha na
  rcases bhw_box w (out.2.1 a y ha na ay) hk with by'|large
  case inr => exact ⟨i,a,z,y,pow,within_trans w ng ga,sn,az,ay,large⟩
  rcases rpow_cases pow with ⟨_,ae⟩|⟨j,d,old,_,pd⟩
  · have pe := within_trans w (within_trans w pg ga)
      (show Within Q e o a e from ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ae⟩)
    exact (hp.2.2.1 (count_bound_antisymm w pe ep)).elim
  have hd := bmo_count w hp.1 old
  have nd := bmo_live w hp.2.1 old
  obtain ⟨u,du⟩ := out.1 d hd nd
  have da := be_mono w hd ep (am_one_right w (cd_axis w hd)) (aq_comm w pd (cd_axis w hd))
  refine ⟨j,d,z,u,old,be_order w hp.1 hp.2.1 hn hd pn pd ga,sn,within_trans w da az,du,?_⟩
  intro bu
  obtain ⟨v,kv⟩ := (an_group w).reversible.toProbeSum.total k k
  have vb := be_mono w hk tp (aq_comm w ((ri_double w two).mpr kv) (cd_axis w hk))
    (aq_comm w pk (cd_axis w hk))
  exact big (be_extent w vb (bq_box_diff w by' bu (an_swap w (bv_power w data hp old pd du hit ay)) kv))

#print axioms byp_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
