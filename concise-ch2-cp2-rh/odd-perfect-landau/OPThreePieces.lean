import OPPartial

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Keep the first product hp that passes x along a prime factorization.
    Its predecessor h and the crossing prime p are each at most x.
    The complementary factor is at most x by the square bound. -/
theorem op_three_pieces (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (all : ∀ p, CountPrime Q e o p → CountDvd Q e o p b → Within Q e o p x) :
    ∃ h p k u, rc_count Q e o h ∧ CountPrime Q e o p ∧ rc_count Q e o k ∧
      am_mul Q e o h p u ∧ am_mul Q e o u k b ∧
      Within Q e o h x ∧ Within Q e o p x ∧ Within Q e o k x := by
  have ha := count_mul w hx hx xx
  have hb := rc_succ ha ae
  have xb := (op_bound w hb hx).resolve_left (fun bx =>
    read_no_back w ⟨e,count_one w,am_one_live w,ae⟩ (within_trans w bx (count_square_bound w hx xx)))
  have crossing : ∃ h p u, rc_count Q e o h ∧ CountPrime Q e o p ∧ am_mul Q e o h p u ∧
      Within Q e o h x ∧ Smaller Q e o x u ∧ CountDvd Q e o u b := by
    refine count_prime_induction w hb (roc_live w ha ae) (fun y => Smaller Q e o x y →
      ∃ h p u, rc_count Q e o h ∧ CountPrime Q e o p ∧ am_mul Q e o h p u ∧
        Within Q e o h x ∧ Smaller Q e o x u ∧ CountDvd Q e o u y) ?_ ?_ xb
    · intro y ye xy
      obtain ⟨j,hj,jx⟩ := (rc_cases hx).resolve_left nx
      exact (read_no_back w xy ⟨j,hj,(ag_rows w ye am_refl am_refl).mpr (an_swap w jx)⟩).elim
    intro p j y hp hj _ ih pj xy
    have jp := aq_comm w pj (cd_axis w hj)
    rcases op_bound w hj hx with jx|xj
    · exact ⟨j,p,y,hj,hp,jp,jx,xy,cd_self w (count_mul w hp.1 hj pj)⟩
    obtain ⟨h,q,u,hh,hq,hq',hx',xu,uj⟩ := ih xj
    exact ⟨h,q,u,hh,hq,hq',hx',xu,cd_trans w uj ⟨p,hp.1,jp⟩⟩
  obtain ⟨h,p,u,hh,hp,hp',hx',xu,ub⟩ := crossing
  have px := all p hp (cd_trans w ⟨h,hh,aq_comm w hp' (cd_axis w hp.1)⟩ ub)
  obtain ⟨k,hk,uk⟩ := ub
  have kx := (op_small w hx nx xx ae (count_mul w hh hp.1 hp') hk uk).resolve_left (read_no_back w xu)
  exact ⟨h,p,k,u,hh,hp,hk,hp',uk,hx',px,kx⟩

#print axioms op_three_pieces
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
