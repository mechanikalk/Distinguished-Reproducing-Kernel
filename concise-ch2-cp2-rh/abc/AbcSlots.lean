import AbcGroupHeight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k l p q r u v x y z : X}

/-- Each summand inherits a strict upper bound on the sum. -/
theorem abc_slot_split (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xy : IntrinsicSum Q x y r) (rk : Smaller Q e o r k) :
    Smaller Q e o x k ∧ Smaller Q e o y k := by
  exact ⟨(abc_order w hk hx).resolve_left
      (fun kx => read_no_back w rk (within_trans w kx ⟨y,hy,xy⟩)),
    (abc_order w hk hy).resolve_left
      (fun ky => read_no_back w rk (within_trans w ky ⟨x,hx,an_swap w xy⟩))⟩

/-- Separate the three counts and the common allowance from the
    single comparison of x + y + z + 3l with k. -/
theorem abc_slots (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (hz : rc_count Q e o z) (hk : rc_count Q e o k)
    (lp : IntrinsicSum Q l l p) (pq : IntrinsicSum Q p l q)
    (xy : IntrinsicSum Q x y r) (rz : IntrinsicSum Q r z v)
    (vu : IntrinsicSum Q v q u) (uk : Smaller Q e o u k) :
    Within Q e o l k ∧ Smaller Q e o x k ∧ Smaller Q e o y k ∧ Smaller Q e o z k := by
  have hp := count_add w hl hl lp
  have hq := count_add w hp hl pq
  have hr := count_add w hx hy xy
  have hv := count_add w hr hz rz
  obtain ⟨vk,qk⟩ := abc_slot_split w hk hv hq vu uk
  obtain ⟨rk,zk⟩ := abc_slot_split w hk hr hz rz vk
  obtain ⟨xk,yk⟩ := abc_slot_split w hk hx hy xy rk
  obtain ⟨i,hi,_,qi⟩ := qk
  have lq : Within Q e o l q := ⟨p,hp,an_swap w pq⟩
  exact ⟨within_trans w lq ⟨i,hi,qi⟩,xk,yk,zk⟩

#print axioms abc_slot_split
#print axioms abc_slots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
