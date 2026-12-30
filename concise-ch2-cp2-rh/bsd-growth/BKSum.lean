import BKStride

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

theorem bk_same (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (l : BOScan Q e o F o n u) (r : BOScan Q e o F o n v) : SameRow Q u v :=
  bo_prefix w am_refl (fun x y a b hx nx _ => data.2.2 x y a b hx nx) l r am_refl

theorem bk_empty (w : rw_marked Q e o f M D P) (no : SameRow Q n o)
    (l : BOScan Q e o F o n u) : SameRow Q u o := by
  rcases bo_cases l with ⟨_,uo⟩|⟨a,_,ha,_,an',_⟩
  · exact uo
  exact (roc_live w ha an' no).elim

theorem bk_next (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ha : rc_count Q e o a) (ab : IntrinsicSum Q a e b)
    (old : BOScan Q e o F o a u) (hit : F b v) (new : BOScan Q e o F o b t) :
    IntrinsicSum Q u v t := by
  obtain ⟨s,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  have read := bo_next ha old ab (.inl ⟨cd_zero w (rc_succ ha ab) am_refl,v,hit,uv⟩)
  exact (ag_rows w am_refl am_refl (bk_same w data read new)).mp uv

theorem bk_zero (w : rw_marked Q e o f M D P)
    (zero : ∀ a b, rc_count Q e o a → ¬ SameRow Q a o → F a b → SameRow Q b o)
    (l : BOScan Q e o F o n u) : SameRow Q u o := by
  refine l (fun _ s => SameRow Q s o) (fun _ _ _ uo => uo) ?_
  rintro a b i j ha ih ab (⟨_,r,br,ir⟩|⟨_,ij⟩)
  · exact am_trans (am_rev ((rc_add_zero w (zero b r (rc_succ ha ab) (roc_live w ha ab) br)).mp ir)) ih
  exact am_trans (am_rev ij) ih

/-- Add at the same index before the scan or afterwards. -/
theorem bk_sum (w : rw_marked Q e o f M D P)
    (g : BOData Q e o G) (h : BOData Q e o H)
    (add : ∀ a b c d, rc_count Q e o a → ¬ SameRow Q a o →
      F a b → G a c → H a d → IntrinsicSum Q b c d)
    (l : BOScan Q e o F o n u) (r : BOScan Q e o G o n v)
    (out : BOScan Q e o H o n t) : IntrinsicSum Q u v t := by
  refine l (fun x a => ∀ b c, BOScan Q e o G o x b →
    BOScan Q e o H o x c → IntrinsicSum Q a b c) ?_ ?_ v t r out
  · intro x a xo ao b c old new
    exact (rc_add_zero w (bk_empty w xo old)).mpr (am_trans ao (am_rev (bk_empty w xo new)))
  intro x y a b hx ih xy step c d old new
  have hy := rc_succ hx xy
  have ny := roc_live w hx xy
  obtain ⟨_,i,yi,ai⟩ := step.resolve_right (fun no => no.1 (cd_zero w hy am_refl))
  obtain ⟨j,yj⟩ := g.1 y hy ny
  obtain ⟨k,yk⟩ := h.1 y hy ny
  obtain ⟨l,gl⟩ := bo_exists w g (rc_null am_refl) hx
  obtain ⟨m,hm⟩ := bo_exists w h (rc_null am_refl) hx
  exact bp_grid w (ih l m gl hm) (add y i j k hy ny yi yj yk)
    (bk_next w h hx xy hm yk new) ai (bk_next w g hx xy gl yj old)

#print axioms bk_same
#print axioms bk_empty
#print axioms bk_next
#print axioms bk_zero
#print axioms bk_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
