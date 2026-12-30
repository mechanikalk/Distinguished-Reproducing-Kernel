import BGeBase
import BGePeriod
import BGeRows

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

/-- For R = 1 - p S 1 and a = t - 1, the original two column
    corrections give (p G - N) + p S R = a R at each input. -/
theorem bge_column_value (w : rw_marked Q e o f M D P)
    (ae : IntrinsicSum Q a e t) (Na : IntrinsicSum Q N a p)
    (px : am_mul Q e o p x z) (rz : IntrinsicSum Q r z e)
    (shift : ∀ l, am_mul Q e o p y l → IntrinsicSum Q s l x)
    (step : BEEq Q e o p t e x y v)
    (pv : am_mul Q e o p v u) (cN : IntrinsicSum Q c N u)
    (ps : am_mul Q e o p s d) (ar : am_mul Q e o a r b) :
    IntrinsicSum Q d c b := by
  obtain ⟨l,h,q,py,tx,el,vh⟩ := step
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rp := ad_axis w px
  have ra := ad_axis w ar
  obtain ⟨m,pl,_⟩ := am_total w rp l
  obtain ⟨j,ph,_⟩ := am_total w rp h
  obtain ⟨k,pq,_⟩ := am_total w rp q
  obtain ⟨g,az,_⟩ := am_total w ra z
  have bg := ag_distrib w rz ar az (am_one_right w ra)
  have zg := an_swap w (ad_right w grp ae az am_one_left (packet_commute w px tx ph))
  have dm := ag_distrib w (shift l py) ps pl px
  obtain ⟨i,dg⟩ := plus d g
  have im := bp_swap w dm zg dg
  have uj := ag_distrib w vh pv ph pq
  have pm := ag_distrib w el (am_one_right w rp) pl pq
  obtain ⟨l₁,ui⟩ := plus u i
  have up := (ag_rows w am_refl am_refl (grp.cancel
    (an_swap w (defect_assoc w ui im uj)) (an_swap w pm) am_refl)).mp ui
  obtain ⟨q₁,ci⟩ := plus c i
  have ca := (ag_rows w am_refl am_refl (grp.cancel
    (az_rotate w (an_swap w cN) ci up) Na am_refl)).mp ci
  obtain ⟨h₁,cd⟩ := plus c d
  exact an_swap w ((ag_rows w am_refl am_refl (grp.cancel
    (an_swap w (defect_assoc w cd dg ca)) (an_swap w bg) am_refl)).mp cd)

/-- On the unit row the contribution of a retained column is N/p.
    Its cleared residual is the difference of two thin readings. -/
theorem bge_column (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ht : Whole Q e o t)
    (ep : IntrinsicSum Q e p i) (Nt : IntrinsicSum Q N t i)
    (out : BOData Q e o G) (rel : BEFilter Q e o p t (BAOnes Q e) G) :
    BGeRate Q e o N p G := by
  have grp := an_group w
  obtain ⟨a,ea⟩ := grp.reversible.onto e t
  have ae := an_swap w ea
  have ha := bpo_diff w ht (.inl (count_one w)) ae
  obtain ⟨q,Nq⟩ := grp.reversible.toProbeSum.total N a
  have Na := (ag_rows w am_refl am_refl
    (grp.cancel (an_swap w (defect_assoc w Nq ae Nt)) ep am_refl)).mp Nq
  have wp : Whole Q e o p := .inl hp.1
  have hN := bpo_diff w wp ha Na
  obtain ⟨R,data,thin,period⟩ := bge_period w hp
  have spaced := bk_stride w data hp.1 hp.2.1
  have small := be_forward_stride w data hp.1 hp.2.1 thin
  obtain ⟨U,left,scale⟩ := bge_mul w spaced wp
  obtain ⟨V,right,mult⟩ := bge_mul w data ha
  obtain ⟨H,src,sub⟩ := bge_residual w out hN wp
  refine ⟨H,src,?_,sub⟩
  refine (bin_thin w left src right ?_ (brv_scale w spaced left wp scale small)).mpr
    (brv_scale w data right ha mult thin)
  intro n d c b hn nn nd nc nb
  obtain ⟨v,nv⟩ := out.1 n hn nn
  obtain ⟨u,pv,_⟩ := am_total w (cd_axis w hp.1) v
  obtain ⟨r,nr⟩ := data.1 n hn nn
  obtain ⟨s,ns⟩ := spaced.1 n hn nn
  have link : ∃ x y, BKStride Q e o (BAOnes Q e) p n x ∧
      BKStride Q e o (BKStride Q e o (BAOnes Q e) p) p n y ∧
      ∀ l, am_mul Q e o p y l → IntrinsicSum Q s l x := by
    rcases ns with ⟨j,hj,pj,js⟩|⟨miss,so⟩
    · have nj := fun jo => nn ((am_zero w pj).mpr (.inr jo))
      obtain ⟨y,jy⟩ := (bk_stride w (ba_ones w) hp.1 hp.2.1).1 j hj nj
      exact ⟨e,y,.inl ⟨j,hj,pj,am_refl⟩,.inl ⟨j,hj,pj,jy⟩,
        fun l => period j y s l hj nj jy js⟩
    exact ⟨o,o,.inr ⟨miss,am_refl⟩,.inr ⟨miss,am_refl⟩,
      fun _ py => (rc_add_zero w ((am_zero w py).mpr (.inr am_refl))).mpr so⟩
  obtain ⟨x,y,nx,ny,shift⟩ := link
  obtain ⟨z,px,_⟩ := am_total w (cd_axis w hp.1) x
  exact bge_column_value w ae Na px (period n x r z hn nn nx nr px) shift
    (rel n e x y v hn nn am_refl nx ny nv) pv (sub n v c u hn nn nv nc pv)
    (scale n s d hn nn ns nd) (mult n r b hn nn nr nb)

#print axioms bge_column_value
#print axioms bge_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
