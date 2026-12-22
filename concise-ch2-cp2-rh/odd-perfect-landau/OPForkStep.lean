import OPForkLift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Reduction to the old product has exactly two lifts at
    each row when adjoining a fresh odd prime with a root. -/
theorem op_fork_step (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) (root : TurnRoot Q e o p)
    (mp : am_mul Q e o m p n) (cop : CountCoprime Q e o m p) :
    OPForkDouble Q (OPForkRoot Q e o m) (OPForkRoot Q e o n)
      (fun x y => CongruentCount Q e o m y x) := by
  have move : ∀ x y a, OPForkRoot Q e o m x → OPForkRoot Q e o m y →
      SameRow Q x y → CongruentCount Q e o m a x → CongruentCount Q e o m a y :=
    fun _ _ _ left _ xy ax => residue_trans w hm ax (residue_of_row w hm nm left.1 xy)
  have mn : CountDvd Q e o m n := ⟨p,hp.1,mp⟩
  have pn : CountDvd Q e o p n := ⟨m,hm,aq_comm w mp (cd_axis w hp.1)⟩
  refine ⟨move,fun _ r => op_fork_project w hm nm mn r,?_,?_⟩
  · intro x y a b left right ra _ ax by' ab
    exact residue_small_eq w hm left.1 right.1 left.2.1 right.2.1
      (residue_trans w hm (residue_symm ax)
        (residue_trans w hm (residue_of_row w hm nm ra.1 ab) by'))
  intro x left
  obtain ⟨i,j,ri,rj,_,diff,all⟩ := op_fork_prime w two hp odd root
  obtain ⟨a,ra,ax,ai,onlyA⟩ := op_fork_lift w hm hp.1 nm hp.2.1 mp cop left ri
  obtain ⟨b,rb,bx,bj,onlyB⟩ := op_fork_lift w hm hp.1 nm hp.2.1 mp cop left rj
  refine ⟨a,b,ra,rb,ax,bx,?_,?_⟩
  · intro ab
    exact diff (residue_small_eq w hp.1 ri.1 rj.1 ri.2.1 rj.2.1
      (residue_trans w hp.1 (residue_symm ai)
        (residue_trans w hp.1 (residue_of_row w hp.1 hp.2.1 ra.1 ab) bj)))
  intro c rc cx
  obtain ⟨k,rk,ck⟩ := op_fork_project w hp.1 hp.2.1 pn rc
  rcases all k rk with ki|kj
  · exact .inl (onlyA c rc cx (residue_trans w hp.1 ck (residue_of_row w hp.1 hp.2.1 rk.1 ki)))
  exact .inr (onlyB c rc cx (residue_trans w hp.1 ck (residue_of_row w hp.1 hp.2.1 rk.1 kj)))

#print axioms op_fork_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
