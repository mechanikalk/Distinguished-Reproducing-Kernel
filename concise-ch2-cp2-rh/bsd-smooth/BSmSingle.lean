import BSmShift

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

/-- The indicator of one position respects row agreement. -/
theorem bsm_one (w : rw_marked Q e o f M D P) (p : X) :
    BOData Q e o (BFsKeep Q o (fun d => SameRow Q d p) (BAOnes Q e)) := by
  refine bfs_keep w (ba_ones w) ⟨fun i _ _ => hs_row_cases w i p,?_⟩
  intro d a _ _ da
  exact ⟨am_trans (am_rev da),am_trans da⟩

/-- After one pass this indicator is exactly the test for multiples. -/
theorem bsm_multiple (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (read : BODiv Q e o (BFsKeep Q o (fun d => SameRow Q d p) (BAOnes Q e)) d x) :
    (CountDvd Q e o p d → SameRow Q x e) ∧ (¬ CountDvd Q e o p d → SameRow Q x o) := by
  have coeff := bsm_one w p
  have terms := bl_cols w (ba_ones w) coeff hd nd
  obtain ⟨u,pass⟩ := bo_exists w terms (rc_null am_refl) hd
  have ux := ba_fold_column w coeff hd nd (bo_inside w) pass read
  constructor
  · intro hit
    have pd := divisor_within w hp nd hit
    obtain ⟨m,hm,pm⟩ := hit
    refine am_rev (am_trans (bqr_single w terms hp np pd ?_ ?_ pass) ux)
    · exact ⟨e,e,.inl ⟨am_refl,am_refl⟩,.inl ⟨m,hm,pm,am_refl⟩,am_one_left⟩
    rintro a y _ _ _ ne ⟨b,c,ab,_,bc⟩
    exact (am_zero w bc).mpr (.inl (ab.resolve_left (fun bad => ne bad.1)).2)
  intro miss
  refine am_trans (am_rev ux) (bk_zero w ?_ pass)
  intro a y ha na ay
  rcases hs_row_cases w a p with ap|ne
  · exact (bb_pass_value w coeff ha na ay).2 (fun ad => miss (cd_move w ad ap am_refl))
  obtain ⟨b,c,ab,_,bc⟩ := ay
  exact (am_zero w bc).mpr (.inl (ab.resolve_left (fun bad => ne bad.1)).2)

/-- With a single spacing retained, its signed contribution survives
    the scan on the nose up to row agreement. -/
theorem bsm_one_at (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hn : rc_count Q e o n)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (pn : Within Q e o p n)
    (one : BKAt Q e o G n p v)
    (full : BOScan Q e o (BLAt Q e o G (BFsKeep Q o (fun d => SameRow Q d p) (BAOnes Q e)) n) o n u) :
    SameRow Q v u := by
  refine bqr_single w (bl_at_data w data (bsm_one w p) hn) hp np pn ?_ ?_ full
  · exact ⟨e,v,.inl ⟨am_refl,am_refl⟩,one,am_one_left⟩
  rintro a y _ _ _ ne ⟨b,c,ab,_,bc⟩
  exact (am_zero w bc).mpr (.inl (ab.resolve_left (fun bad => ne bad.1)).2)

#print axioms bsm_one
#print axioms bsm_multiple
#print axioms bsm_one_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
