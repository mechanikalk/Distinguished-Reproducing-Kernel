import BDsPass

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Both ways of indexing the factor pairs use the same products. -/
theorem bds_flip (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) :
    BOAgree Q e o (BDsPass Q e o F G) (BDsPass Q e o G F) := by
  intro n t v hn nn scan other
  obtain ⟨rows,cols⟩ := bl_pairs w data coeff n
  have rowSum := bk_scan_data w rows cols hn
  have colSum := bk_scan_data (R':=fun d m t => BLPair Q e o F G n m d t) w cols rows hn
  obtain ⟨r,first⟩ := bo_exists w rowSum (rc_null am_refl) hn
  obtain ⟨s,second⟩ := bo_exists w colSum (rc_null am_refl) hn
  have rs := bk_swap w rows cols hn hn first second
  have rt := bo_forward w (bl_cols w data coeff hn nn) (bl_pair_row w data coeff hn nn) first scan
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
  exact am_trans (am_rev rt) (am_trans rs sv)

theorem bds_change (w : rw_marked Q e o f M D P)
    (out : BOData Q e o H) (coeff : BOData Q e o G)
    (rel : BOAgree Q e o F H) :
    BOAgree Q e o (BDsPass Q e o F G) (BDsPass Q e o H G) := by
  intro n x y hn nn l r
  refine bo_forward w (bl_cols w out coeff hn nn) ?_ l r
  rintro m u v hm nm ⟨a,b,ma,mb,ab⟩ ⟨c,d,mc,md,cd⟩
  exact am_congr w ab cd (coeff.2.2 m m a c hm nm am_refl ma mc)
    (be_scan_outer w out hm nm rel n b d hn nn mb md)

theorem bds_agree (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (out : BOData Q e o G) (rel : BOAgree Q e o F G) (thin : BOThin Q e o F) :
    BOThin Q e o G :=
  bo_thin w data ((bo_total_iff w data out).mpr rel) thin

#print axioms bds_flip
#print axioms bds_change
#print axioms bds_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
