import BLTotal
import BLPrime

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F G : X → X → Prop}
variable {e o f n u v z : X}

/-- Keep the weighted totals at every spacing except the unit. -/
def BLRest (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (n m v : X) : Prop :=
  (SameRow Q m e ∧ SameRow Q v o) ∨ (¬ SameRow Q m e ∧ BLAt Q e o F G n m v)

theorem bl_rest_data (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (hn : rc_count Q e o n) :
    BOData Q e o (BLRest Q e o F G n) := by
  have obs := bl_at_data w data coeff hn
  refine ⟨?_,?_,?_⟩
  · intro x hx nx
    rcases hs_row_cases w x e with xe|ne
    · exact ⟨o,.inl ⟨xe,am_refl⟩⟩
    obtain ⟨t,xt⟩ := obs.1 x hx nx
    exact ⟨t,.inr ⟨ne,xt⟩⟩
  · rintro x t hx nx (⟨_,to'⟩|⟨_,xt⟩)
    · exact .inl (rc_null to')
    exact obs.2.1 x t hx nx xt
  rintro x y s t hx nx xy (⟨xe,so⟩|⟨ne,xs⟩) (⟨ye,to'⟩|⟨ny,yt⟩)
  · exact am_trans so (am_rev to')
  · exact (ny (am_trans (am_rev xy) xe)).elim
  · exact (ne (am_trans xy ye)).elim
  exact obs.2.2 x y s t hx nx xy xs yt

/-- The return law fixes the coefficient at spacing one, and every
    positive index is a multiple of one with itself as quotient. -/
theorem bl_rest_unit (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (coeff : BOData Q e o G) (ret : BLReturn Q e o F G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (total : BOTotal Q e o F n u) : BLAt Q e o F G n e u := by
  obtain ⟨a,ea⟩ := coeff.1 e (count_one w) (am_one_live w)
  have stride := bk_stride w data (count_one w) (am_one_live w)
  obtain ⟨b,read⟩ := (bo_sum_data w (bo_sum_data w stride)).1 n hn nn
  have ub : SameRow Q u b := by
    refine bk_total_prefix w stride ?_ total read
    intro x i j hx nx _ xi xj
    exact stride.2.2 x x i j hx nx am_refl (.inl ⟨x,hx,am_one_left,xi⟩) xj
  exact ⟨a,b,ea,read,am_move w am_one_left (am_rev (bl_one w data unit coeff ret ea)) ub am_refl⟩

/-- Separate the original total from the contribution of all larger
    spacings. Their sum is fixed by the indices alone. -/
theorem bl_drop (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (coeff : BOData Q e o G) (ret : BLReturn Q e o F G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (total : BOTotal Q e o F n u)
    (rest : BOScan Q e o (BLRest Q e o F G n) o n v)
    (index : BOTotal Q e o (BLIndex Q) n z) : IntrinsicSum Q u v z := by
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
  obtain ⟨t,all⟩ := bo_exists w obs (rc_null am_refl) hn
  have tz := bl_total w data coeff ret hn all index
  refine (ag_rows w am_refl am_refl tz).mp
    (bk_sum w (bl_rest_data w data coeff hn) obs ?_ start rest all)
  rintro x i j k hx nx (⟨xe,iu⟩|⟨ne,io⟩) tail xk
  · have jo := (tail.resolve_right (fun no => no.1 xe)).2
    have eu := bl_rest_unit w data unit coeff ret hn nn total
    have uk := obs.2.2 e x u k (count_one w) (am_one_live w) (am_rev xe) eu xk
    exact (rc_add_zero w jo).mpr (am_trans iu uk)
  have xj := (tail.resolve_left (fun hit => ne hit.1)).2
  exact an_swap w ((rc_add_zero w io).mpr (obs.2.2 x x j k hx nx am_refl xj xk))

#print axioms BLRest
#print axioms bl_rest_data
#print axioms bl_rest_unit
#print axioms bl_drop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
