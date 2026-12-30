import BYyChange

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

/-- An index missed by the marked prime retains the original coefficient,
    since both earlier strides have zero entries there. -/
theorem byy_off (w : rw_marked Q e o f M D P)
    (rel : BEFilter Q e o p a G H) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (miss : ¬ CountDvd Q e o p n) (nx : G n x) (ny : H n y) : SameRow Q y x := by
  obtain ⟨l,r,s,pl,ar,xl,yr⟩ := rel n x o o y hn nn nx
    (.inr ⟨miss,am_refl⟩) (.inr ⟨miss,am_refl⟩) ny
  have lo := (am_zero w pl).mpr (.inr am_refl)
  have ro := (am_zero w ar).mpr (.inr am_refl)
  exact am_trans ((rc_add_zero w ro).mp yr) (am_rev ((rc_add_zero w lo).mp xl))

/-- Even a perfect match at the prime leaves the marked values unbounded.
    A different prime supplies a large entry at itself or its square. -/
theorem byy_peak (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (hp : CountPrime Q e o p) (read : BARead Q e o A B p F c r) :
    ¬ BYyBounded Q e o (BMvRead Q e o A B p k F G) := by
  rintro ⟨b,t,hb,ht,late⟩
  obtain ⟨hk,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨d,ck⟩ := plus c k
  obtain ⟨a,da⟩ := grp.reversible.onto d p
  have hc : rc_count Q e o c := by
    obtain ⟨_,_,scan⟩ := read
    exact (count_read_counts w scan).2.1
  obtain ⟨_,pd⟩ := plus p d
  have ha := be_integer w (bq_box_diff w (be_self w hp.1)
    (be_self w (count_add w hc hk ck)) (an_swap w da) pd)
  obtain ⟨H,out,rel⟩ := be_square_supply w data hp.1 hp.2.1 ha
  obtain ⟨u,tt⟩ := plus t t
  obtain ⟨s,uu⟩ := plus u u
  have hu := count_add w ht ht tt
  obtain ⟨i,bi⟩ := plus b e
  obtain ⟨j,ij⟩ := plus i e
  obtain ⟨l,jl⟩ := plus j e
  have hl := rc_succ (rc_succ (rc_succ hb bi) ij) jl
  have pair := byd_pair w hA hB mask nh path (count_add w hu hu uu)
  obtain ⟨q,_,hq,_,qp,⟨v,hv,_,lv⟩,n,x,hn,qn,place,nx,big⟩ :=
    bv_witness w (bv_join w (bv_keep hp.1 hp.2.1) (bv_join w (bce_after w hl) pair))
  have pq : ¬ CountDvd Q e o p q := fun hit =>
    qp (cd_move w (cd_self w hp.1) (bhc_prime w hp hq hit) am_refl)
  have miss : ¬ CountDvd Q e o p n := by
    intro hit
    rcases place with nq|qq
    · exact pq (cd_move w hit am_refl nq)
    exact pq ((count_euclid w hp hq.1 hq.1 qq hit).resolve_left pq)
  have nn : ¬ SameRow Q n o := fun no => miss (cd_zero w hp.1 no)
  obtain ⟨y,ny⟩ := out.1 n hn nn
  have huge : ¬ Box Q e o y s := fun box => big (bo_box w (byy_off w rel hn nn miss nx ny) box)
  obtain ⟨m,z,hm,nm,bm,total,large⟩ := byd_peak w out ht tt uu hb bi ij jl
    (within_trans w ⟨v,hv,lv⟩ qn) ny huge
  exact large (late m z hm nm bm ((byd_read w data hp read ck da ha out rel hm nm).mpr total))

#print axioms byy_off
#print axioms byy_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
