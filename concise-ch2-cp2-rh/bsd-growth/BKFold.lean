import BKSwap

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

/-- Equality of row sums through the endpoint can be used twice.
    The same two scan rules do all the work, including at index zero. -/
theorem bk_total_prefix (w : rw_marked Q e o f M D P) (g : BOData Q e o G)
    (same : ∀ x a b, rc_count Q e o x → ¬ SameRow Q x o → Within Q e o x n →
      F x a → G x b → SameRow Q a b)
    (l : BOTotal Q e o F n u) (r : BOTotal Q e o G n v) :
    SameRow Q u v := by
  refine bo_prefix w am_refl ?_ l r am_refl
  intro x y a b hx nx xn xy left right
  refine bo_prefix w am_refl ?_ left right xy
  intro i j c d hi ni ix ij input output
  obtain ⟨k,ik⟩ := g.1 i hi ni
  exact am_trans (same i c k hi ni (within_trans w ix xn) input ik)
    (g.2.2 i j k d hi ni ij ik output)

/-- Taking running sums in the second coordinate preserves both
    readings of the rectangle. -/
theorem bk_rows (w : rw_marked Q e o f M D P)
    (rows : ∀ a, rc_count Q e o a → ¬ SameRow Q a o → BOData Q e o (R' a))
    (cols : ∀ b, rc_count Q e o b → ¬ SameRow Q b o → BOData Q e o (fun a t => R' a b t))
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) :
    BOData Q e o (BOScan Q e o (R' a) o) ∧
    BOData Q e o (fun b t => BOScan Q e o (R' b) o a t) :=
  ⟨bo_sum_data w (rows a ha na),bk_scan_data w rows cols ha⟩

theorem bk_fold (w : rw_marked Q e o f M D P)
    (rows : ∀ a, rc_count Q e o a → ¬ SameRow Q a o → BOData Q e o (R' a))
    (cols : ∀ b, rc_count Q e o b → ¬ SameRow Q b o → BOData Q e o (fun a t => R' a b t))
    (hn : rc_count Q e o n) (hm : rc_count Q e o m)
    (l : BOScan Q e o (fun a t => BOTotal Q e o (R' a) m t) o n u)
    (r : BOTotal Q e o (fun b t => BOScan Q e o (fun a s => R' a b s) o n t) m v) :
    SameRow Q u v := by
  have both := fun a ha na => bk_rows w rows cols (a:=a) ha na
  have data := bk_scan_data (R':=fun b c t => R' c b t) w cols rows hn
  have ds := bk_scan_data (R':=fun b c t => BOScan Q e o (R' c) o b t) w
    (fun b hb nb => (both b hb nb).2) (fun c hc nc => (both c hc nc).1) hn
  obtain ⟨z,line⟩ := bo_exists w ds (rc_null am_refl) hm
  have uz := bk_swap (R':=fun a => BOScan Q e o (R' a) o) w
    (fun a ha na => (both a ha na).1) (fun b hb nb => (both b hb nb).2) hn hm l line
  refine am_trans uz (bo_prefix w am_refl ?_ line r am_refl)
  intro a b s t ha na _ ab first second
  obtain ⟨i,mid⟩ := bo_exists w data (rc_null am_refl) ha
  exact am_trans (bk_swap w rows cols hn ha first mid)
    ((bo_sum_data w data).2.2 a b i t ha na ab mid second)

#print axioms bk_total_prefix
#print axioms bk_rows
#print axioms bk_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
