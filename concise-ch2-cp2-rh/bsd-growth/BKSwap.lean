import BKSum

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

theorem bk_scan_data (w : rw_marked Q e o f M D P)
    (rows : ∀ a, rc_count Q e o a → ¬ SameRow Q a o → BOData Q e o (R' a))
    (cols : ∀ b, rc_count Q e o b → ¬ SameRow Q b o → BOData Q e o (fun a t => R' a b t))
    (hm : rc_count Q e o m) :
    BOData Q e o (fun a t => BOScan Q e o (R' a) o m t) := by
  refine ⟨fun a ha na => bo_exists w (rows a ha na) (rc_null am_refl) hm,
    fun a _ ha na => bo_signed w (rows a ha na),?_⟩
  intro x y u v hx nx xy l r
  refine bo_prefix w am_refl ?_ l r am_refl
  intro a b s t ha na _ ab left right
  have row := rows y (count_move w hx xy) (fun yo => nx (am_trans xy yo))
  obtain ⟨z,yz⟩ := row.1 a ha na
  exact am_trans ((cols a ha na).2.2 x y s z hx nx xy left yz)
    (row.2.2 a b z t ha na ab yz right)

/-- Traverse the same rectangle first by one coordinate, then by the other. -/
theorem bk_swap (w : rw_marked Q e o f M D P)
    (rows : ∀ a, rc_count Q e o a → ¬ SameRow Q a o → BOData Q e o (R' a))
    (cols : ∀ b, rc_count Q e o b → ¬ SameRow Q b o → BOData Q e o (fun a t => R' a b t))
    (hn : rc_count Q e o n) (hm : rc_count Q e o m)
    (l : BOScan Q e o (fun a t => BOScan Q e o (R' a) o m t) o n u)
    (r : BOScan Q e o (fun b t => BOScan Q e o (fun a s => R' a b s) o n t) o m v) :
    SameRow Q u v := by
  have columns := fun a ha => bk_scan_data (R':=fun b c s => R' c b s) w cols rows
    (m:=a) ha
  refine l (fun x i => rc_count Q e o x → ∀ j,
    BOScan Q e o (fun b t => BOScan Q e o (fun a s => R' a b s) o x t) o m j →
      SameRow Q i j) ?_ ?_ hn v r
  · intro x i xo io _ j scan
    exact am_trans io (am_rev (bk_zero w (fun _ _ _ _ => bk_empty w xo) scan))
  intro x y i j hx ih xy step hy k scan
  obtain ⟨_,t,line,it⟩ := step.resolve_right (fun no => no.1 (cd_zero w hy am_refl))
  obtain ⟨z,before⟩ := bo_exists w (columns x hx) (rc_null am_refl) hm
  have iz := ih hx z before
  have zt := bk_sum w (rows y hy (roc_live w hx xy)) (columns y hy)
    (fun b a c d hb nb => bk_next w (cols b hb nb) hx xy) before line scan
  exact (an_group w).single ((ag_rows w iz am_refl am_refl).mp it) zt

#print axioms bk_scan_data
#print axioms bk_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
