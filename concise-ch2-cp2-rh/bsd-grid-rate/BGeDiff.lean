import BGeRel
import BGePeriod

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

/-- Taking the difference with the p-spaced copy preserves the
    original relation with the same two multipliers. -/
theorem bge_diff (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (df : BOData Q e o F) (dg : BOData Q e o G) (dh : BOData Q e o H)
    (dr : BOData Q e o R) (ds : BOData Q e o S)
    (a : BGeRel Q e o u v F G H) (b : BGeRel Q e o u v R S T)
    (fr : BSpDiff Q e o p F R) (gs : BSpDiff Q e o p G S) : BSpDiff Q e o p H T := by
  intro n x y t hn nn nx ny nt
  obtain ⟨f₁,nf⟩ := df.1 n hn nn
  obtain ⟨g₁,ng⟩ := dg.1 n hn nn
  obtain ⟨r,nr⟩ := dr.1 n hn nn
  obtain ⟨s,ns⟩ := ds.1 n hn nn
  obtain ⟨i,ni⟩ := (bk_stride w df hp.1 hp.2.1).1 n hn nn
  obtain ⟨j,nj⟩ := (bk_stride w dg hp.1 hp.2.1).1 n hn nn
  have ru := cd_axis w hu
  have rv := cd_axis w hv
  obtain ⟨A,uf,_⟩ := am_total w ru f₁
  obtain ⟨B,vg,_⟩ := am_total w rv g₁
  obtain ⟨C₁,ur,_⟩ := am_total w ru r
  obtain ⟨D₁,vs,_⟩ := am_total w rv s
  obtain ⟨E,ui,_⟩ := am_total w ru i
  obtain ⟨J,vj,_⟩ := am_total w rv j
  have whole := a n f₁ g₁ x A B hn nn nf ng nx uf vg
  have rest := b n r s t C₁ D₁ hn nn nr ns nt ur vs
  have spaced := bge_stride w df dg dh hp a n i j y E J hn nn ni nj ny ui vj
  have ce := ag_distrib w (fr n f₁ i r hn nn nf ni nr) ur ui uf
  have dj := ag_distrib w (gs n g₁ j s hn nn ng nj ns) vs vj vg
  obtain ⟨z,ty⟩ := (an_group w).reversible.toProbeSum.total t y
  have zb := bp_grid w rest spaced ce ty dj
  exact (ag_rows w am_refl am_refl ((an_group w).cancel
    (an_swap w zb) (an_swap w whole) am_refl)).mp ty

/-- Removing the multiples of p from the ones row leaves rate
    (p − 1)/p. The cleared residual is the original periodic row. -/
theorem bge_ones (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d) (de : IntrinsicSum Q d e p) :
    ∃ G, BOData Q e o G ∧ BSpDiff Q e o p (BAOnes Q e) G ∧ BGeRate Q e o d p G := by
  have ones := ba_ones w
  have rp := cd_axis w (rc_succ hd de)
  have stride := bk_stride w ones hp.1 hp.2.1
  obtain ⟨G,data,sub⟩ := bge_sub w ones stride
  obtain ⟨H,out,thin,period⟩ := bge_period w hp
  refine ⟨G,data,fun n a b c hn nn na nb nc => sub n c b a hn nn nc nb na,
    H,out,thin,?_⟩
  intro n x y z hn nn nx ny px
  obtain ⟨v,nv⟩ := stride.1 n hn nn
  obtain ⟨r,pv,_⟩ := am_total w rp v
  have zr := ag_distrib w (sub n x v e hn nn nx nv am_refl) px pv
    (am_one_right w rp)
  obtain ⟨t,yd⟩ := (an_group w).reversible.toProbeSum.total y d
  have tr := bp_swap w (period n v y r hn nn nv ny pv) (an_swap w de) yd
  exact (ag_rows w am_refl am_refl ((an_group w).cancel
    (an_swap w tr) (an_swap w zr) am_refl)).mp yd

#print axioms bge_diff
#print axioms bge_ones
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
