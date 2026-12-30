import BFsBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m n p t u : X} {F : X → X → Prop}

/-- On the input side a prime factor adds precisely its test against t. -/
theorem bfs_inside_mul (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hn : rc_count Q e o n) (pn : am_mul Q e o p n m) :
    BFsInside Q e o t m ↔ BFsInside Q e o t n ∧ CountDvd Q e o p t := by
  constructor
  · intro h
    exact ⟨fun q hq qn => h q hq
      (cd_trans w qn ⟨p,hp.1,aq_comm w pn (cd_axis w hn)⟩),h p hp ⟨n,hn,pn⟩⟩
  rintro ⟨old,pt⟩ q hq qm
  rcases count_euclid w hq hp.1 hn pn qm with qp|qn
  · exact cd_trans w qp pt
  exact old q hq qn

theorem bfs_inside (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t) :
    BFsTest Q e o (BFsInside Q e o t) := by
  constructor
  · intro n hn nn
    refine count_prime_induction w hn nn
      (fun a => BFsInside Q e o t a ∨ ¬ BFsInside Q e o t a) ?_ ?_
    · intro a ae
      refine .inl ?_
      intro p hp pa
      obtain ⟨b,hb,pb⟩ := cd_move w pa am_refl ae
      exact (hp.2.2.1 (factor_one w hp.1 hb pb).1).elim
    intro p a b hp ha _ old pa
    have test := bfs_inside_mul (t := t) w hp ha pa
    rcases old with yes|no
    · rcases cd_decide w hp.1 ht with hit|miss
      · exact .inl (test.mpr ⟨yes,hit⟩)
      exact .inr (fun h => miss (test.mp h).2)
    exact .inr (fun h => no (test.mp h).1)
  intro n m _ _ nm
  exact ⟨fun h p hp pm => h p hp (cd_move w pm am_refl (am_rev nm)),
    fun h p hp pn => h p hp (cd_move w pn am_refl nm)⟩

theorem bfs_stable (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (_ht : rc_count Q e o t) (pt : CountDvd Q e o p t) :
    BFsStable Q e o p (BFsInside Q e o t) := by
  intro n m hn _ pn
  have test := bfs_inside_mul (t := t) w hp hn pn
  exact ⟨fun h => test.mpr ⟨h,pt⟩,fun h => (test.mp h).1⟩

/-- On the support side only the newly admitted prime can distinguish
    the two tests. It must already have been allowed if it occurs in n. -/
theorem bfs_inside_more (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ht : rc_count Q e o t) (pt : am_mul Q e o p t u) (n : X) :
    BFsInside Q e o t n ↔ BFsInside Q e o u n ∧ (CountDvd Q e o p n → CountDvd Q e o p t) := by
  constructor
  · intro h
    exact ⟨fun q hq qn => cd_trans w (h q hq qn)
      ⟨p,hp.1,aq_comm w pt (cd_axis w ht)⟩,h p hp⟩
  rintro ⟨h,back⟩ q hq qn
  rcases count_euclid w hq hp.1 ht pt (h q hq qn) with qp|qt
  · exact cd_trans w qp (back (cd_move w qn (bhc_prime w hq hp qp) am_refl))
  exact qt

theorem bfs_step (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hp : CountPrime Q e o p) (ht : rc_count Q e o t) (pt : am_mul Q e o p t u)
    (miss : ¬ CountDvd Q e o p t) :
    BOAgree Q e o (BFsKeep Q o (BFsInside Q e o u) (BSpCut Q e o p F))
      (BFsKeep Q o (BFsInside Q e o t) F) := by
  intro n x y hn nn left right
  have test := bfs_inside_more w hp ht pt n
  rcases right with ⟨old,ny⟩|⟨no,yo⟩
  · have cut := (left.resolve_right (fun bad => bad.1 (test.mp old).1)).2
    exact data.2.2 n n x y hn nn am_refl
      (cut.resolve_left (fun yes => miss (old p hp yes.1))).2 ny
  refine am_trans ?_ (am_rev yo)
  rcases left with ⟨keep,⟨_,xo⟩|⟨pass,_⟩⟩|⟨_,xo⟩
  · exact xo
  · exact (no (test.mpr ⟨keep,fun pn => (pass pn).elim⟩)).elim
  exact xo

theorem bfs_dup (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hp : CountPrime Q e o p) (ht : rc_count Q e o t) (pt : am_mul Q e o p t u)
    (hit : CountDvd Q e o p t) :
    BOAgree Q e o (BFsKeep Q o (BFsInside Q e o u) F) (BFsKeep Q o (BFsInside Q e o t) F) := by
  intro n x y hn nn left right
  have test := bfs_inside_more w hp ht pt n
  rcases right with ⟨old,ny⟩|⟨no,yo⟩
  · exact data.2.2 n n x y hn nn am_refl
      (left.resolve_right (fun bad => bad.1 (test.mp old).1)).2 ny
  exact am_trans (left.resolve_left (fun yes => no (test.mpr ⟨yes.1,fun _ => hit⟩))).2 (am_rev yo)

#print axioms bfs_inside_mul
#print axioms bfs_inside
#print axioms bfs_stable
#print axioms bfs_inside_more
#print axioms bfs_step
#print axioms bfs_dup
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
