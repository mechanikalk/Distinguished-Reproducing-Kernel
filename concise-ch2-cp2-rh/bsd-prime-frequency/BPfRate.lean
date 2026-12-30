import BPfTotal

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
variable {E₀ : X → Prop}

/-- Taking magnitudes a second time changes no entry of the
    magnitude scan, up to equality of rows. -/
theorem bpf_abs (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (read : BOScan Q e o (BSmSize Q e o (BSmSize Q e o G)) o n y) :
    BOScan Q e o (BSmSize Q e o G) o n y := by
  have mag := bmag_size_data w data
  have hn : rc_count Q e o n :=
    read (fun i _ => rc_count Q e o i) (fun _ _ io _ => rc_null io)
      (fun _ _ _ _ hi _ ij _ => rc_succ hi ij)
  obtain ⟨z,scan⟩ := bo_exists w mag (rc_null am_refl) hn
  refine ba_fold_move w scan (am_rev (bo_forward w mag ?_ read scan))
  intro a x b ha na left right
  exact (bmag_size_data w mag).2.2 a a x b ha na am_refl left
    ⟨right.1,b,right,.inl am_refl⟩

/-- The original signed layer and its magnitudes meet exactly the
    same estimate. The latter provably fails the square-scale test. -/
theorem bpf_rate (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BPfRate Q e o h G k ∧
      BPfRate Q e o h (BSmSize Q e o G) k ∧ ¬ BOThin Q e o (BSmSize Q e o G) := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  obtain ⟨k,hk,nk,budget⟩ := bpf_prefix w hA hB mask nh path
  obtain ⟨_,_,_,all⟩ := bmd_uniform w hA hB mask nh (count_one w) (am_one_live w) hi
  refine ⟨k,hk,nk,bpf_convert w data budget,bpf_convert w (bmag_size_data w data) ?_,
    (all i G path (bo_inside w)).1.2.2⟩
  intro n s y b l u v hn full read nn nb sy kl
  exact budget n s y b l u v hn full (bpf_abs w data read) nn nb sy kl

#print axioms bpf_abs
#print axioms bpf_rate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
