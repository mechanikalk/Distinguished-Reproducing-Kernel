import BHsReturn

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

/-- A uniform bound p on the first sums gives a bound p n on the
    double total. The cutoff m p then works at magnification m. -/
theorem bge_bounded (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (bound : ∀ n x, rc_count Q e o n → BOScan Q e o H o n x → Box Q e o x p) :
    BOThin Q e o H := by
  have linear : ∀ n x y, BOTotal Q e o H n x → am_mul Q e o p n y → Box Q e o x y := by
    intro n x y total pn
    refine total (fun i a => ∀ b, am_mul Q e o p i b → Box Q e o a b) ?_ ?_ y pn
    · intro i a io ao b pi
      have bo := (am_zero w pi).mpr (.inr io)
      exact bo_box w (am_trans bo (am_rev ao)) (be_self w (rc_null bo))
    intro i j a b hi old ij step u pj
    have hj := rc_succ hi ij
    obtain ⟨_,v,read,av⟩ := step.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
    obtain ⟨t,_,pi⟩ := cd_mul w hp hi
    exact be_plus w (old t pi) (bound j v hj read) av
      (ag_distrib w ij pi (am_one_right w (cd_axis w hp)) pj)
  intro m hm _
  obtain ⟨b,hb,mp⟩ := cd_mul w hm hp
  refine ⟨b,hb,?_⟩
  intro n u y z hn _ bn total mu nn
  obtain ⟨t,_,pn⟩ := cd_mul w hp hn
  obtain ⟨v,_,bv⟩ := cd_mul w hb hn
  exact be_extent w (be_mono w hn bn (aq_comm w bv (cd_axis w hn)) nn)
    (bq_box_mul w (be_self w hm) (linear n u t total pn) mu (bhc_assoc w mp pn bv))

/-- Subtract p units at each multiple of p. The first sum through
    n is exactly the remainder on division by p. -/
theorem bge_period (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) :
    ∃ H, BOData Q e o H ∧ BOThin Q e o H ∧
    ∀ n x z y, rc_count Q e o n → ¬ SameRow Q n o →
      BKStride Q e o (BAOnes Q e) p n x → H n z → am_mul Q e o p x y →
      IntrinsicSum Q z y e := by
  have ones := ba_ones w
  have stride := bk_stride w ones hp.1 hp.2.1
  obtain ⟨H,out,law⟩ := bjt_supply w ones hp (show Whole Q e o e from .inl (count_one w))
  have rule : ∀ n x z y, rc_count Q e o n → ¬ SameRow Q n o →
      BKStride Q e o (BAOnes Q e) p n x → H n z → am_mul Q e o p x y →
      IntrinsicSum Q z y e := by
    intro n x z y hn nn hit hz py
    obtain ⟨a,b,ea,pb,zb⟩ := law n e x z hn nn am_refl hit hz
    exact (ag_rows w am_refl (am_congr w pb py am_refl am_refl)
      (am_congr w ea am_one_left am_refl am_refl)).mp zb
  refine ⟨H,out,bge_bounded w hp.1 ?_,rule⟩
  obtain ⟨G,data,scale⟩ := bjt_scale w stride (show Whole Q e o p from .inl hp.1)
  have rel : ∀ n a b z, rc_count Q e o n → ¬ SameRow Q n o →
      BAOnes Q e n a → G n b → H n z → IntrinsicSum Q z b a := by
    intro n a b z hn nn ae gb hz
    obtain ⟨x,hit⟩ := stride.1 n hn nn
    exact (ag_rows w am_refl am_refl (am_rev ae)).mp
      (rule n x z b hn nn hit hz (scale n x b hn nn hit gb))
  intro n z hn read
  obtain ⟨_,atN⟩ := bo_exists w (bo_sum_data w stride) (rc_null am_refl) hn
  obtain ⟨_,q,r,_,_,_,_,_,_,_,_,_,⟨_,hr,⟨d,hd,_,rd⟩,x,pq,xr⟩,_,_,_,_,_,first,scan,_⟩ :=
    bk_interpolate w ones hp.1 hp.2.1 hn atN
  obtain ⟨a,left⟩ := bo_exists w ones (rc_null am_refl) hn
  obtain ⟨b,mid⟩ := bo_exists w data (rc_null am_refl) hn
  have bx := am_congr w (bl_fold_scale w data (cd_axis w hp.1) scale scan mid)
    pq am_refl (ba_triangle_scan w first)
  have sum := bsp_diff_scan w data out rel left mid read
  have xz := (ag_rows w bx am_refl (ba_triangle_scan w left)).mp (an_swap w sum)
  exact ⟨r,hr,⟨d,hd,rd⟩,.inl ((an_group w).cancel xz xr am_refl)⟩

#print axioms bge_bounded
#print axioms bge_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
