import BLPair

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- The return is symmetric. Each product appears once in either scan. -/
theorem bl_flip (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (ret : BLReturn Q e o F G) : BLReturn Q e o G F := by
  intro n v hn nn other
  obtain ⟨rows,cols⟩ := bl_pairs w data coeff n
  have rowSum := bk_scan_data w rows cols hn
  have colSum := bk_scan_data (R':=fun d m t => BLPair Q e o F G n m d t) w cols rows hn
  obtain ⟨r,first⟩ := bo_exists w rowSum (rc_null am_refl) hn
  obtain ⟨s,second⟩ := bo_exists w colSum (rc_null am_refl) hn
  have rs := bk_swap w rows cols hn hn first second
  have original := bl_cols w data coeff hn nn
  obtain ⟨t,scan⟩ := bo_exists w original (rc_null am_refl) hn
  have rt := bo_forward w original (bl_pair_row w data coeff hn nn) first scan
  have matchAt : BOAgree Q e o (fun d t =>
      BOScan Q e o (fun m z => BLPair Q e o F G n m d z) o n t)
      (fun d t => BLTerm Q e o G F d n t) := by
    intro d x y hd nd line term
    have out := (bl_pairs w coeff data n).1 d hd nd
    obtain ⟨z,trans⟩ := bo_exists w out (rc_null am_refl) hn
    have xz := bo_forward w out (fun _ _ _ hm nm => bl_pair_same w data coeff hm nm hd nd)
      line trans
    exact am_trans xz (bl_pair_row w coeff data hn nn d z y hd nd trans term)
  have sv := bo_forward w (bl_cols w coeff data hn nn) matchAt second other
  exact am_trans (am_rev sv) (am_trans (am_rev rs) (am_trans rt (ret n t hn nn scan)))

#print axioms bl_flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
