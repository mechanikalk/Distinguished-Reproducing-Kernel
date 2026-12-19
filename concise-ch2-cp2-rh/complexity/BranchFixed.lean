import BranchReal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {m j : X}

/-- Replacing a base by its opposite preserves each doubled power
    while changing the table. -/
theorem branch_even (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (dd : IntrinsicSum Q d d m)
    (live : ¬ SameRow Q a o) (ra : Aligned Q e a) (ax : rpow_at Q e o a m x) :
    ∃ b T, IntrinsicSum Q a b o ∧ ¬ SameRow Q a b ∧ rpow_at Q e o b m x ∧
      SameViews Q T ∧ ∀ i, T e i ↔ Q b i := by
  obtain ⟨p,aa,_⟩ := am_total w ra a
  have nz : ¬ SameRow Q p o := fun h => ((am_zero w aa).mp h).elim live live
  obtain ⟨b,T,ab,diff,bb,r,eb⟩ := branch_other w aa nz
  obtain ⟨u,_,au,_⟩ := rpow_total w ra hd
  obtain ⟨v,_,bv,_⟩ := rpow_total w (ad_axis w bb) hd
  have px := (rpow_product w aa au au).mpr ((rpow_add_iff w au au dd).mp ax)
  exact ⟨b,T,ab,diff,rpow_add w bv bv dd ((rpow_product w bb bv bv).mp px),r,eb⟩

/-- At positive depth the symmetric tables are either absent or exactly
    two. One and only one of those two has an actual diagonal contact. -/
theorem branch_fixed (w : rw_marked Q e o f M D P) (ee : Q e e)
    (two : IntrinsicSum Q e e t) (power : rpow_at Q e o t j m)
    (hd : rc_count Q e o d) (dd : IntrinsicSum Q d d m)
    (live : ¬ SameRow Q x o) :
    let stage := fun d x (T : X → X → Prop) =>
      SameViews Q T ∧ ∃ a, (∀ i, T e i ↔ Q a i) ∧ rpow_at Q e o a d x
    let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
    let hit := fun T : X → X → Prop => ∃ z, T z z
    ((∃ T, stage m x T ∧ fixed T) ↔ ro_real_square Q e o x) ∧
    (ro_real_square Q e o x →
      ∃ S T, stage m x S ∧ stage m x T ∧ fixed S ∧ fixed T ∧ hit S ∧ ¬ hit T ∧
        ¬ (∀ i j, S i j ↔ T i j) ∧
        ∀ V, stage m x V →
          (fixed V ↔ (∀ i j, S i j ↔ V i j) ∨ (∀ i j, T i j ↔ V i j)) ∧
          (hit V ↔ ∀ i j, S i j ↔ V i j)) := by
  intro stage fixed hit
  have need : (∃ T, stage m x T ∧ fixed T) → ro_real_square Q e o x := by
    rintro ⟨T,⟨r,a,ea,ax⟩,h⟩
    obtain ⟨u,_,au,_⟩ := rpow_total w (branch_action w ee r ea).1 hd
    exact ⟨u,branch_real_power w ((branch_symmetric w ee r ea).mp h) au,
      (rpow_add_iff w au au dd).mp ax⟩
  have first (hx : ro_real_square Q e o x) :
      ∃ S a, SameViews Q S ∧ (∀ i, S e i ↔ Q a i) ∧
        ro_real_square Q e o a ∧ rpow_at Q e o a m x := by
    obtain ⟨a,ha,ax⟩ := branch_real_depth w two power x hx
    obtain ⟨S,r,ea⟩ := branch_realize w (branch_count w two power).2.1 live
      (am_star_axis w (ro_self w ha)) ax
    exact ⟨S,a,r,ea,ha,ax⟩
  refine ⟨⟨need,?_⟩,?_⟩
  · intro hx
    obtain ⟨S,a,s,ea,ha,ax⟩ := first hx
    exact ⟨S,⟨s,a,ea,ax⟩,(branch_symmetric w ee s ea).mpr (ro_self w ha)⟩
  intro hx
  obtain ⟨S,a,s,ea,ha,ax⟩ := first hx
  obtain ⟨ra,nz,_⟩ := branch_action w ee s ea
  obtain ⟨b,T,ab,diff,bx,r,eb⟩ := branch_even w hd dd nz ra ax
  have fa := ro_self w ha
  have fb := branch_real_neg w fa ab
  have fs := (branch_symmetric w ee s ea).mpr fa
  have ft := (branch_symmetric w ee r eb).mpr fb
  have yes := (branch_hit w ee s ea).mpr ha
  have no : ¬ hit T := fun h => nz (ro_proper w ha ((branch_hit w ee r eb).mp h) ab).1
  refine ⟨S,T,⟨s,a,ea,ax⟩,⟨r,b,eb,bx⟩,fs,ft,yes,no,
    fun h => diff ((branch_same_scale w s r ea eb).mp h),?_⟩
  rintro V ⟨v,c,ec,cx⟩
  have sv := branch_same_scale w s v ea ec
  have tv := branch_same_scale w r v eb ec
  have pick : fixed V → (∀ i j, S i j ↔ V i j) ∨ (∀ i j, T i j ↔ V i j) := by
    intro h
    rcases branch_real_pair w two power ax cx fa ((branch_symmetric w ee v ec).mp h)
        with eq|neg
    · exact .inl (sv.mpr eq)
    exact .inr (tv.mpr (an_unique w ab neg))
  refine ⟨⟨pick,?_⟩,⟨?_,?_⟩⟩
  · rintro (eq|eq) i j'
    · exact (eq i j').symm.trans ((fs i j').trans (eq j' i))
    exact (eq i j').symm.trans ((ft i j').trans (eq j' i))
  · intro h
    have fc := ro_self w ((branch_hit w ee v ec).mp h)
    rcases pick ((branch_symmetric w ee v ec).mpr fc) with eq|eq
    · exact eq
    obtain ⟨z,hz⟩ := h
    exact (no ⟨z,(eq z z).mpr hz⟩).elim
  intro eq
  obtain ⟨z,hz⟩ := yes
  exact ⟨z,(eq z z).mp hz⟩

#print axioms branch_even
#print axioms branch_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
