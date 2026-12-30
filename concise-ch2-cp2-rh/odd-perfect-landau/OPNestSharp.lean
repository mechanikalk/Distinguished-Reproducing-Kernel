import OPNestCollision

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

/-- The exact content of avoiding fewer rows than there are marks.
    If a unit is absent, the cofactors must be pairwise coprime. -/
theorem op_nest_sharp {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S h v)
    (pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q) :
    (∀ k, Smaller Q e o k h → OPNestAvoid Q e o d b S k) ↔
    (∃ p, S p ∧ OPNestRead Q e o d b p e) ∨
      (∀ p r q i, S p → S r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
        (¬ SameRow Q p r) → CountCoprime Q e o q i) := by
  have read : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q ∧ rc_count Q e o q := by
    intro p sp
    obtain ⟨q,rd⟩ := pick p sp
    exact ⟨q,rd,rd.2.1⟩
  constructor
  · intro avoid
    rcases op_nest_threshold_cases w prod read (fun _ _ _ _ _ _ => op_nest_same w two)
      with ⟨p,q,sp,rd,qe⟩|⟨B,k,u,_,ok,_,meet⟩
    · obtain ⟨hp,_,x,a,n,hx,bx,dx,xp,xx,ae,pq⟩ := rd
      exact .inl ⟨p,sp,hp,count_one w,x,a,n,hx,bx,dx,xp,xx,ae,am_move w pq am_refl qe am_refl⟩
    right
    intro p r q i sp sr pq ri pr c hc cq ci
    refine (hs_row_cases w c e).resolve_right ?_
    intro ne
    obtain ⟨s,ss,se⟩ := op_nest_collision w two prod pick avoid sp sr pr pq ri hc ne cq ci
    obtain ⟨y,by',j,hj,yj⟩ := meet s e ss se
    exact (ok y by').2 (factor_one w (ok y by').1 hj yj).1
  rintro (unit|apart) k kh B i u blocks ok ik
  · obtain ⟨g,hg,_,kg⟩ := kh
    exact (op_nest_unit w two prod pick).mpr unit B i u blocks ok (within_trans w ik ⟨g,hg,kg⟩)
  exact op_nest_sparse w prod read (fun p r q i y sp sr pq ri pr => apart p r q i sp sr pq ri pr y)
    blocks ok (op_limit_strict w (op_row_counts w blocks).1 (op_row_counts w prod).1 ik kh)

#print axioms op_nest_sharp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
