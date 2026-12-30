import RowFixed
import RowAreaReturn
import TrackBalance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D P : X → X → Prop} {K L : X → X → X → Prop}
variable {e o f x y z d : X}

/-- Both column laws are supplied by the same solution. -/
theorem sr_ratio_readings (sol : rax_solution Q e K L) :
    Concise.ContactInput.readings Q e K L := by
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact (tl_formula w).mpr ⟨k,l⟩

/-- Add the unit to each count, so even a zero count gives a positive
    denominator. Evaluate the resulting ratio on the two signed tables. -/
def sr_ratio (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (x y z : X) :=
  ∃ u v, IntrinsicSum Q x e u ∧ IntrinsicSum Q y e v ∧ trm_ratio Q e o K L u v z

theorem sr_ratio_unit (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L)
    (cx : rc_count Q e o x) (cy : rc_count Q e o y) :
    (∃ z, sr_ratio Q e o K L x y z) ∧
      ∀ z, sr_ratio Q e o K L x y z → (SameRow Q z e ↔ SameRow Q x y) := by
  constructor
  · obtain ⟨u,_,xu,_⟩ := rc_successor w cx
    obtain ⟨v,_,yv,_⟩ := rc_successor w cy
    obtain ⟨a,h⟩ := trm_ratio_total w read
      (ro_rise w (roc_nonnegative w cx) (ro_unit w) xu)
      (ro_rise w (roc_nonnegative w cy) (ro_unit w) yv)
    exact ⟨a,u,v,xu,yv,h⟩
  rintro a ⟨u,v,xu,yv,h⟩
  have pu := ro_rise w (roc_nonnegative w cx) (ro_unit w) xu
  have pv := ro_rise w (roc_nonnegative w cy) (ro_unit w) yv
  obtain ⟨_,p,q,up,vq,qa⟩ := trm_ratio_law w read pu pv h
  have pq := cq_pos w pv vq
  exact ((am_cancel w pq.2 qa (am_one_right w (cq_axis w pq))).trans
    (trq_cube_eq w pu pv up vq)).trans
      ⟨rc_injective w xu yv,fun row =>
        (an_group w).single ((ag_rows w row am_refl am_refl).mp xu) yv⟩

/-- Even when the scalar names have aliases, the unit itself can be
    taken as the answer exactly for agreement of the input rows. -/
theorem sr_ratio_exact (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L)
    (cx : rc_count Q e o x) (cy : rc_count Q e o y) :
    sr_ratio Q e o K L x y e ↔ SameRow Q x y := by
  obtain ⟨⟨a,h⟩,unit⟩ := sr_ratio_unit w read cx cy
  refine ⟨fun t => (unit e t).mp am_refl,?_⟩
  intro row
  have eq := (unit a h).mpr row
  obtain ⟨u,v,xu,yv,p,q,r,s,up,vr,ps⟩ := h
  exact ⟨u,v,xu,yv,p,q,r,s,up,vr,am_move w ps am_refl am_refl eq⟩

/-- Which side of the unit the reading falls on detects the direction
    of the step, including a possible return to a smaller count. -/
theorem sr_ratio_order (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L)
    (cx : rc_count Q e o x) (cy : rc_count Q e o y) (h : sr_ratio Q e o K L x y z) :
    (ro_less Q e o z e ↔ ro_less Q e o x y) ∧
    (ro_less Q e o e z ↔ ro_less Q e o y x) := by
  obtain ⟨u,v,xu,yv,ratio⟩ := h
  have pu := ro_rise w (roc_nonnegative w cx) (ro_unit w) xu
  have pv := ro_rise w (roc_nonnegative w cy) (ro_unit w) yv
  obtain ⟨_,p,q,up,vq,qz⟩ := trm_ratio_law w read pu pv ratio
  have pq := cq_pos w pv vq
  have one := am_one_right w (cq_axis w pq)
  have cubes {a b r s : X} (pa : ro_positive Q e o a) (pb : ro_positive Q e o b)
      (ar : cq_cube Q e o a r) (bs : cq_cube Q e o b s) :
      ro_less Q e o r s ↔ ro_less Q e o a b := by
    refine ⟨?_,cq_strict w pa pb ar bs⟩
    intro lt
    rcases ro_total w (ro_self w pa.1) (ro_self w pb.1) with eq|l|g
    · exact False.elim (ro_strict w lt (cq_agree w ar bs eq))
    · exact l
    exact False.elim (ro_reverse w lt (cq_strict w pb pa bs ar g))
  exact ⟨((ro_dilate w pq qz one).trans (cubes pu pv up vq)).trans
      (ro_translate w (an_swap w xu) (an_swap w yv)).symm,
    ((ro_dilate w pq one qz).trans (cubes pv pu vq up)).trans
      (ro_translate w (an_swap w yv) (an_swap w xu)).symm⟩

/-- Move both positive inputs toward the same target, observing the two
    signed columns before and after. Equality is left for the test. -/
def sr_ratio_shift (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (d x y a b : X) :=
  ∃ u v r s, IntrinsicSum Q x e u ∧ IntrinsicSum Q y e v ∧
    trq_move Q e o d u r ∧ trq_move Q e o d v s ∧
    trm_ratio Q e o K L u v a ∧ trm_ratio Q e o K L r s b

/-- Every positive target gives a comparison. With scalar names
    distinguished, the unchanged reading is literally the unit. -/
theorem sr_ratio_return (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (pin : DistinctAxis Q e)
    (pd : ro_positive Q e o d) (cx : rc_count Q e o x) (cy : rc_count Q e o y) :
    (∃ a b, sr_ratio_shift Q e o K L d x y a b) ∧
      ∀ a b, sr_ratio_shift Q e o K L d x y a b →
        (a=b ↔ SameRow Q x y) ∧ (a=b ↔ a=e) := by
  constructor
  · obtain ⟨a,u,v,xu,yv,h⟩ := (sr_ratio_unit w read cx cy).1
    obtain ⟨r,ur⟩ := trm_next w pd (ro_rise w (roc_nonnegative w cx) (ro_unit w) xu)
    obtain ⟨s,vs⟩ := trm_next w pd (ro_rise w (roc_nonnegative w cy) (ro_unit w) yv)
    obtain ⟨b,t⟩ := trm_ratio_total w read ur.2.1 vs.2.1
    exact ⟨a,b,u,v,r,s,xu,yv,ur,vs,h,t⟩
  rintro a b ⟨u,v,r,s,xu,yv,ur,vs,h,t⟩
  have pb := (trm_ratio_law w read ur.2.1 vs.2.1 t).1
  have lit : a=b ↔ SameRow Q a b :=
    ⟨fun eq => eq ▸ am_refl,fun row => pin (rw_exact pin (cq_axis w pb)) row⟩
  have same : a=b ↔ SameRow Q x y :=
    (lit.trans (trq_ratio_fixed w read pd ur vs h t)).trans
      ⟨rc_injective w xu yv,fun row =>
        (an_group w).single ((ag_rows w row am_refl am_refl).mp xu) yv⟩
  have unit := (sr_ratio_unit w read cx cy).2 a ⟨u,v,xu,yv,h⟩
  exact ⟨same,(same.trans unit.symm).trans
    ⟨fun row => pin (rw_exact pin am_unit) row,fun eq => eq ▸ am_refl⟩⟩

#print axioms sr_ratio_readings
#print axioms sr_ratio
#print axioms sr_ratio_unit
#print axioms sr_ratio_exact
#print axioms sr_ratio_order
#print axioms sr_ratio_shift
#print axioms sr_ratio_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
