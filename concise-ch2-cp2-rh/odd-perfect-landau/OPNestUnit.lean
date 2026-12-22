import OPNestThreshold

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

/-- The divisor rows are chosen after the marked rows. -/
def OPNestAvoid (Q : X → X → Prop) (e o d b : X) (S : X → Prop) (k : X) : Prop :=
  ∀ (B : X → Prop) i u, OPRowProduct Q e o B i u →
    (∀ c, B c → rc_count Q e o c ∧ ¬ SameRow Q c e) → Within Q e o i k →
    ∃ p q, S p ∧ OPNestRead Q e o d b p q ∧ ∀ c, B c → ¬ CountDvd Q e o c q

/-- A marked row determines its residual row in every even scan. -/
theorem op_nest_same (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (eq : SameRow Q p r) (left : OPNestRead Q e o d b p q)
    (right : OPNestRead Q e o d b r i) : SameRow Q q i := by
  obtain ⟨hp,hq,x,a,n,hx,_,dx,xp,xx,ae,pq⟩ := left
  obtain ⟨_,hi,y,c,m,hy,_,dy,yr,yy,ce,ri⟩ := right
  exact op_nest_threshold_unique w two hp eq hx dx xp xx ae hq pq hy dy yr yy ce hi ri

/-- With h marks, avoiding every choice of at most h nonunit rows
    is equivalent to reading the unit at one of the marks. -/
theorem op_nest_unit {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S h v)
    (pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q) :
    OPNestAvoid Q e o d b S h ↔ ∃ p, S p ∧ OPNestRead Q e o d b p e := by
  constructor
  · intro avoid
    have read : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q ∧ rc_count Q e o q := by
      intro p sp
      obtain ⟨q,rd⟩ := pick p sp
      exact ⟨q,rd,rd.2.1⟩
    obtain ⟨p,q,sp,⟨hp,_,x,a,n,hx,bx,dx,xp,xx,ae,pq⟩,qe⟩ :=
      op_nest_threshold w prod read (fun _ _ _ _ _ _ => op_nest_same w two) avoid
    exact ⟨p,sp,hp,count_one w,x,a,n,hx,bx,dx,xp,xx,ae,am_move w pq am_refl qe am_refl⟩
  rintro ⟨p,sp,rd⟩ B i u _ all _
  refine ⟨p,e,sp,rd,?_⟩
  rintro c bc ⟨j,hj,cj⟩
  exact (all c bc).2 (factor_one w (all c bc).1 hj cj).1

#print axioms OPNestAvoid
#print axioms op_nest_same
#print axioms op_nest_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
