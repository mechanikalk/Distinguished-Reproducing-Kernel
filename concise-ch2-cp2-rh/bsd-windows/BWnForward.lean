import BWnInverse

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

/-- Reading the divisor sum by columns counts the same signed entries.
    A bound for each spacing pays for the whole pass. -/
theorem bwn_forward (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hk : rc_count Q e o k)
    (prices : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n → R i y →
      rc_count Q e o y ∧ ∀ v x, BOScan Q e o (BKStride Q e o F i) o n v →
        am_mul Q e o k v x → Box Q e o x y)
    (scan : BOScan Q e o R o n s) (hit : BOScan Q e o (BODiv Q e o F) o n v)
    (kv : am_mul Q e o k v x) : Box Q e o x s := by
  obtain ⟨_,raw⟩ := bo_exists w data (rc_null am_refl) hn
  have src := bwn_inverse_scans w data hn
  refine scan (fun j z => Within Q e o j n → ∀ a b,
    BOScan Q e o (fun i u => BOScan Q e o (BKStride Q e o F i) o n u) o j a →
    am_mul Q e o k a b → Box Q e o b z) ?_ ?_ (bo_inside w) v x
    (bcr_first w data hn nn raw hit).1 kv
  · intro j z jo zo _ a b read ka
    exact ⟨z,rc_null zo,bo_inside w,.inl (am_trans ((am_zero w ka).mpr
      (.inr (bk_empty w jo read))) (am_rev zo))⟩
  intro i j u z hi ih ij add jn a b read ka
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨_,y,jy,uy⟩ := add.resolve_right (fun miss => miss.1 (cd_zero w hj am_refl))
  obtain ⟨l,prev⟩ := bo_exists w src (rc_null am_refl) hi
  obtain ⟨d,jd⟩ := src.1 j hj nj
  obtain ⟨g,kl,_⟩ := am_total w (cd_axis w hk) l
  obtain ⟨h,kd,_⟩ := am_total w (cd_axis w hk) d
  exact be_plus w (ih (within_trans w ⟨e,count_one w,ij⟩ jn) l g prev kl)
    ((prices j y hj nj jn jy).2 d h jd kd)
    (ag_distrib w (bk_next w src hi ij prev jd read) kl kd ka) uy

#print axioms bwn_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
