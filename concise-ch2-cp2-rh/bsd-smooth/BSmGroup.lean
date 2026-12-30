import BSmSingle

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

/-- The group belonging to p contains every multiple of p in the
    original spacing scan, with no truncation of the cofactor total.
    This identity holds for every positive p through n. -/
theorem bsm_group (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hn : rc_count Q e o n)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (pn : Within Q e o p n)
    (total : BOScan Q e o (BFsKeep Q o (fun d => CountDvd Q e o p d) (BKAt Q e o G n)) o n u)
    (next : BKAt Q e o (BODiv Q e o G) n p v) : SameRow Q u v := by
  have coeff := bsm_one w p
  have col := bo_repeat_data w coeff
  have raw := bk_at_data w data hn
  have out := bo_repeat_data w data
  obtain ⟨x,left⟩ := bo_exists w (bl_at_data w data col hn) (rc_null am_refl) hn
  obtain ⟨y,right⟩ := bo_exists w (bl_at_data w out coeff hn) (rc_null am_refl) hn
  refine am_trans ?_ (am_trans (bsm_shift w data coeff hn left right)
    (am_rev (bsm_one_at w out hn hp np pn next right)))
  refine bo_prefix w am_refl ?_ total left am_refl
  rintro d a i j hd nd _ da di ⟨b,c,ab,ac,bc⟩
  obtain ⟨l,dl⟩ := col.1 d hd nd
  have lb := col.2.2 d a l b hd nd da dl ab
  obtain ⟨yes,no⟩ := bsm_multiple w hp np hd nd dl
  rcases di with ⟨hit,read⟩|⟨miss,io⟩
  · have be := am_trans (am_rev lb) (yes hit)
    exact am_congr w am_one_left bc (am_rev be) (raw.2.2 d a i c hd nd da read ac)
  have bo := am_trans (am_rev lb) (no miss)
  exact am_trans io (am_rev ((am_zero w bc).mpr (.inl bo)))

/-- Both presentations of the contribution exist. -/
theorem bsm_each (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hn : rc_count Q e o n)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (pn : Within Q e o p n) :
    ∃ u v, BOScan Q e o (BFsKeep Q o (fun d => CountDvd Q e o p d) (BKAt Q e o G n)) o n u ∧
      BKAt Q e o (BODiv Q e o G) n p v ∧ SameRow Q u v := by
  have ok : BFsTest Q e o (fun d => CountDvd Q e o p d) :=
    ⟨fun _ hd _ => cd_decide w hp hd,fun _ _ _ _ da =>
      ⟨fun hit => cd_move w hit am_refl da,fun hit => cd_move w hit am_refl (am_rev da)⟩⟩
  obtain ⟨u,total⟩ := bo_exists w (bfs_keep w (bk_at_data w data hn) ok) (rc_null am_refl) hn
  obtain ⟨v,next⟩ := (bk_at_data w (bo_repeat_data w data) hn).1 p hp np
  exact ⟨u,v,total,next,bsm_group w data hn hp np pn total next⟩

#print axioms bsm_group
#print axioms bsm_each
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
