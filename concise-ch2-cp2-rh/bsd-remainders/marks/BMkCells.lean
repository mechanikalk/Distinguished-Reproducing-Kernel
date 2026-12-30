import BMkPoint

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

/-- The original mask already omits the factor two. Both coordinates
    can be read at every retained prime, and the two cells differ. -/
theorem bmk_cells (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (hn : rc_count Q e o n)
    (nn : am_mul Q e o n n q) (hl : rc_count Q e o l)
    (ns : am_mul Q e o n s e) (ls : IntrinsicSum Q l s t)
    (qx : am_mul Q e o q x e) (tx : am_mul Q e o t x y)
    (hA : Whole Q e o A) (mask : BUMask Q e o A o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p m) :
    ∃ i j, BVCell Q e o p o o i ∧ BVCell Q e o p x y j ∧ ¬ SameRow Q i j ∧
      rc_count Q e o i ∧ ¬ SameRow Q i o ∧ Within Q e o i m ∧
      rc_count Q e o j ∧ ¬ SameRow Q j o ∧ Within Q e o j m := by
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨d,ed,_,dh⟩ := ((bu_mask w hA (.inl ho)).2 h mask).2.1
  have pn : ¬ CountDvd Q e o p n := fun hit =>
    keep (cd_trans w (cd_move w hit am_refl ((an_group w).single two ed)) dh)
  have hq := count_mul w hn hn nn
  have pq : ¬ CountDvd Q e o p q := fun hit =>
    (count_euclid w hp hn hn nn hit).elim pn pn
  obtain ⟨u,hu,nq⟩ := cd_mul w hn hq
  have pu : ¬ CountDvd Q e o p u := fun hit =>
    (count_euclid w hp hn hq nq hit).elim pn pq
  obtain ⟨a,ha,ap,xa⟩ := bv_reduce w hp hq pq (.inl (count_one w)) qx
  obtain ⟨v,hv,nl⟩ := cd_mul w hn hl
  obtain ⟨z,nt,_⟩ := am_total w (cd_axis w hn) t
  have hz := rc_succ hv (ag_distrib w ls nl ns nt)
  have qy := packet_commute w tx qx (am_one_right w (ad_axis w tx))
  obtain ⟨b,hb,bp,yb⟩ := bv_reduce w hp hu pu (.inl hz) (am_compose w nq qy nt)
  have op : Smaller Q e o o p :=
    ⟨p,hp.1,hp.2.1,((an_group w).reversible.toProbeSum.zero (ra_origin w) p).1⟩
  have grid := (bq_grid w hp.1 hp.2.1 pp).2
  obtain ⟨i,hi,ni,im,first,_⟩ := grid o o ho ho op op
  obtain ⟨j,hj,nj,jm,last,_⟩ := grid a b ha hb ap bp
  refine ⟨i,j,⟨o,o,first,op,op,bv_equal w hp am_refl,bv_equal w hp am_refl⟩,
    ⟨a,b,last,ap,bp,xa,yb⟩,?_,hi,ni,im,hj,nj,jm⟩
  intro ij
  have ao := (bq_cell_unique w hp.1 last first (am_rev ij)).1
  have miss := bv_blank w (bv_at_move w xa am_refl ao)
  exact bp_odd_one w hp (bhc_signed (bv_square w hp miss (.inl (count_one w)) qx hq am_one_left))

#print axioms bmk_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
