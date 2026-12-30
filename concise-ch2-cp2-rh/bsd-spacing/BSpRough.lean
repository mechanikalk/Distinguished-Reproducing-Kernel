import BSpRoughAvoid

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F : X → X → Prop}
variable {e o f p t u : X}

/-- Keep exactly the inputs that avoid all prime divisors of t. -/
def BSpRough (Q : X → X → Prop) (e o t : X) (F : X → X → Prop) (n x : X) : Prop :=
  (¬ BSpAvoid Q e o t n ∧ SameRow Q x o) ∨ (BSpAvoid Q e o t n ∧ F n x)

theorem bsp_rough_data (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BOData Q e o (BSpRough Q e o t F) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi ni
    rcases bsp_avoid_cases w ht nt hi with yes|no
    · obtain ⟨v,iv⟩ := data.1 i hi ni
      exact ⟨v,.inr ⟨yes,iv⟩⟩
    exact ⟨o,.inl ⟨no,am_refl⟩⟩
  · rintro i v hi ni (⟨_,vo⟩|⟨_,iv⟩)
    · exact .inl (rc_null vo)
    exact data.2.1 i v hi ni iv
  rintro i j x y hi ni ij (⟨no,xo⟩|⟨yes,ix⟩) (⟨miss,yo⟩|⟨keep,jy⟩)
  · exact am_trans xo (am_rev yo)
  · exact (no ((bsp_avoid_move w ij).mpr keep)).elim
  · exact (miss ((bsp_avoid_move w ij).mp yes)).elim
  exact data.2.2 i j x y hi ni ij ix jy

theorem bsp_rough_one (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (one : F e e) : BSpRough Q e o t F e e := by
  refine .inr ⟨(bsp_avoid_cases w ht nt (count_one w)).resolve_right ?_,one⟩
  intro no
  exact no (fun p hp pe pt => bsp_avoid_unit w t p hp pt pe)

theorem bsp_rough_unit (w : rw_marked Q e o f M D P) (data : BOData Q e o F) :
    BOAgree Q e o (BSpRough Q e o e F) F := by
  rintro n x y hn nn (⟨no,_⟩|⟨_,fx⟩) fy
  · exact (no (bsp_avoid_unit w n)).elim
  exact data.2.2 n n x y hn nn am_refl fx fy

/-- Enlarging the multiplier by p is a single cut of the input
    followed by the original test. -/
theorem bsp_rough_more (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : CountPrime Q e o p)
    (ht : rc_count Q e o t) (pt : am_mul Q e o p t u) :
    BOAgree Q e o (BSpRough Q e o u F) (BSpRough Q e o t (BSpCut Q e o p F)) := by
  intro n x y hn nn left right
  have test := bsp_avoid_more w hp ht pt n
  rcases left with ⟨no,xo⟩|⟨yes,fx⟩
  · refine am_trans xo (am_rev ?_)
    rcases right with ⟨_,yo⟩|⟨old,cut⟩
    · exact yo
    rcases cut with ⟨_,yo⟩|⟨miss,_⟩
    · exact yo
    exact (no (test.mpr ⟨old,miss⟩)).elim
  obtain ⟨old,miss⟩ := test.mp yes
  have cut := (right.resolve_left (fun bad => bad.1 old)).2
  exact data.2.2 n n x y hn nn am_refl fx (cut.resolve_left (fun hit => miss hit.1)).2

theorem bsp_rough_dup (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : CountPrime Q e o p)
    (ht : rc_count Q e o t) (pt : am_mul Q e o p t u)
    (div : CountDvd Q e o p t) :
    BOAgree Q e o (BSpRough Q e o u F) (BSpRough Q e o t F) := by
  intro n x y hn nn left right
  have test := bsp_avoid_more w hp ht pt n
  rcases left with ⟨no,xo⟩|⟨yes,fx⟩
  · rcases right with ⟨_,yo⟩|⟨old,_⟩
    · exact am_trans xo (am_rev yo)
    exact (no (test.mpr ⟨old,fun pn => old p hp pn div⟩)).elim
  exact data.2.2 n n x y hn nn am_refl fx
    (right.resolve_left (fun bad => bad.1 (test.mp yes).1)).2

#print axioms BSpRough
#print axioms bsp_rough_data
#print axioms bsp_rough_one
#print axioms bsp_rough_unit
#print axioms bsp_rough_more
#print axioms bsp_rough_dup
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
