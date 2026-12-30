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

theorem bds_unit (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : G e e)
    (hn : rc_count Q e o n)
    (total : BOTotal Q e o F n u) : BLAt Q e o F G n e u := by
  have stride := bk_stride w data (count_one w) (am_one_live w)
  obtain ⟨b,read⟩ := bo_exists w (bo_sum_data w stride) (rc_null am_refl) hn
  have ub : SameRow Q u b := by
    refine bk_total_prefix w stride ?_ total read
    intro x i j hx nx _ xi xj
    exact stride.2.2 x x i j hx nx am_refl (.inl ⟨x,hx,am_one_left,xi⟩) xj
  exact ⟨e,b,unit,read,am_move w am_one_left am_refl ub am_refl⟩

/-- Keep the unit spacing separate from all the others. -/
theorem bds_split (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (unit : G e e)
    (hn : rc_count Q e o n)
    (nn : ¬ SameRow Q n o) (total : BOTotal Q e o F n u)
    (rest : BOScan Q e o (BLRest Q e o F G n) o n v)
    (index : BOTotal Q e o (BDsPass Q e o F G) n z) : IntrinsicSum Q u v z := by
  let first : X → X → Prop := fun m t =>
    (SameRow Q m e ∧ SameRow Q t u) ∨ (¬ SameRow Q m e ∧ SameRow Q t o)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have start : BOScan Q e o first o n u := by
    refine rc_induct hn (fun x => ¬ SameRow Q x o → BOScan Q e o first o x u)
      (fun _ xo nx => (nx xo).elim) ?_ nn
    intro a b ha ih ab _
    have hit := cd_zero w (rc_succ ha ab) (show SameRow Q o o from am_refl)
    rcases hs_row_cases w a o with ao|na
    · have be := am_rev ((rc_add_zero w ao).mp (an_swap w ab))
      exact bo_next ha (bo_start ao am_refl) ab
        (.inl ⟨hit,u,.inl ⟨be,am_refl⟩,(zero u).1⟩)
    have ne := fun be => na (rc_injective w ab (zero e).1 be)
    exact bo_next ha (ih na) ab (.inl ⟨hit,o,.inr ⟨ne,am_refl⟩,(zero u).2⟩)
  have obs := bl_at_data w data coeff hn
  have all := bds_fold w data coeff hn index
  refine (bk_sum w (bl_rest_data w data coeff hn) obs ?_ start rest all)
  rintro x i j k hx nx (⟨xe,iu⟩|⟨ne,io⟩) tail xk
  · have jo := (tail.resolve_right (fun no => no.1 xe)).2
    have eu := bds_unit w data unit hn total
    have uk := obs.2.2 e x u k (count_one w) (am_one_live w) (am_rev xe) eu xk
    exact (rc_add_zero w jo).mpr (am_trans iu uk)
  have xj := (tail.resolve_left (fun hit => ne hit.1)).2
  exact an_swap w ((rc_add_zero w io).mpr (obs.2.2 x x j k hx nx am_refl xj xk))

#print axioms bds_unit
#print axioms bds_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
