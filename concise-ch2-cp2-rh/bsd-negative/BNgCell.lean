import BNgSquare
import BNgGrowth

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

/-- Test the actual surviving grid at depth i. The same prime
    forces loss at its square on every layer through i. -/
theorem bng_cell (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (steps : BPySteps Q e o A B h p i C F G)
    (read : BARead Q e o A B p F c r)
    (hb : rc_count Q e o b) (cb : IntrinsicSum Q c b s) (cover : Within Q e o p s)
    (ii : am_mul Q e o i i l) (bb : am_mul Q e o b b k)
    (lk : IntrinsicSum Q l k t) (small : Smaller Q e o t p)
    (pp : am_mul Q e o p p q) (ji : Within Q e o j i)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) j H) :
    (∃ x, H p x ∧ Smaller Q e o x o) ∨ (∃ y, H q y ∧ Smaller Q e o y o) := by
  have src := (bu_reading w hA hB mask).1
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have main := (bpy_chain w hA hB mask nh steps).2
  obtain ⟨hi,top⟩ := bo_layer w src main
  obtain ⟨hj,data⟩ := bo_layer w src path
  obtain ⟨x,px⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨y,py⟩ := top.1 p hp.1 hp.2.1
  obtain ⟨a,pa⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨c',_,d,also,ci,da⟩ := bmv_trace w hA hB mask hp keep steps pa
  have ay := bo_prime w src unit main hp pa py
  have ax := bo_prime w src unit path hp pa px
  have xy := bds_harmonic_add w (bo_inside w) ji ax ay
  have dy := (ag_rows w (ba_single w also read).1 am_refl am_refl).mp ci
  obtain ⟨m,cy⟩ := (an_group w).reversible.toProbeSum.total c y
  have mp := (an_group w).single (defect_assoc w dy (an_swap w ay) cy) da
  have yb := be_skip w (an_swap w ((ag_rows w am_refl am_refl mp).mp cy)) (an_swap w cb) cover
  obtain ⟨u,_,jj⟩ := cd_mul w hj hj
  obtain ⟨v,_,ji'⟩ := cd_mul w hj hi
  have ul := within_trans w (be_mono w hj ji jj ji')
    (be_mono w hi ji (aq_comm w ji' (cd_axis w hi)) ii)
  obtain ⟨f,uk⟩ := (an_group w).reversible.toProbeSum.total u k
  have ft := bds_harmonic_add w ul (bo_inside w) uk lk
  obtain ⟨z,hz,fz⟩ := ft
  obtain ⟨w',hw,nw,tw⟩ := small
  obtain ⟨g,zw⟩ := (an_group w).reversible.toProbeSum.total z w'
  have ng := fun go => nw (ro_proper w (roc_nonnegative w hz) (roc_nonnegative w hw)
    ((ag_rows w am_refl am_refl go).mp zw)).2
  rcases bng_square w hA hB mask path hp keep pp jj hb bb uk
      ⟨g,count_add w hz hw zw,ng,az_rotate w fz zw tw⟩ px (within_trans w xy yb) with neg|hit
  · exact .inl ⟨x,px,neg⟩
  exact .inr hit

#print axioms bng_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
