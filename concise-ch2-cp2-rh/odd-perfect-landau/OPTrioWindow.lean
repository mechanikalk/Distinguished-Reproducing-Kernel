import OPTrioTest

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


/-- A triple inside the given range. No choice of prime factors
    or of cofactor representatives is part of this test. -/
def OPTrioWindow (Q : X → X → Prop) (e o d U : X) (S : X → Prop) : Prop :=
  ∃ x y z i a l j t k, rc_count Q e o x ∧ rc_count Q e o y ∧ rc_count Q e o z ∧
    Smaller Q e o x U ∧ Smaller Q e o y U ∧ Smaller Q e o z U ∧
    (¬ SameRow Q y x) ∧ (¬ SameRow Q z x) ∧ (¬ SameRow Q z y) ∧
    am_mul Q e o x x i ∧ IntrinsicSum Q i e a ∧ am_mul Q e o y y l ∧ IntrinsicSum Q l e j ∧
    am_mul Q e o z z t ∧ IntrinsicSum Q t e k ∧ OPTrioTest Q e o d a j k S

theorem op_trio_miss {S : X → Prop} {U : X} (w : rw_marked Q e o f M D P) :
    (∃ p, S p ∧ OPNestRead Q e o d b p e) → ¬ OPTrioWindow Q e o d U S := by
  rintro unit ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,test⟩
  exact op_trio_unit w unit test

/-- Any bound for the least contact bounds the three inputs. -/
theorem op_trio_range {S : X → Prop} {H U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S H v)
    (dh : Within Q e o d H) (hu : rc_count Q e o U)
    (pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q)
    (apart : ∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i)
    (boundM : ∀ m B, OPContactMinimum Q e o d b S m → OPRowProduct Q e o B H m →
      (∀ c, B c → OPContactFactor Q e o d b S c) → Within Q e o m U) :
    ((∃ p, S p ∧ OPNestRead Q e o d b p e) ↔ ¬ OPTrioWindow Q e o d U S) ∧
    ((∃ p, S p ∧ OPNestRead Q e o d b p e) ∨ OPTrioWindow Q e o d U S) := by
  have miss : (∃ p, S p ∧ OPNestRead Q e o d b p e) → ¬ OPTrioWindow Q e o d U S :=
    op_trio_miss w
  rcases op_contact_minimum w two prod pick apart with unit|⟨m,B,first,rows,all⟩
  · exact ⟨⟨miss,fun _ => unit⟩,.inl unit⟩
  have mu := boundM m B first rows all
  have bound : ∀ x, rc_count Q e o x → Smaller Q e o x m → Smaller Q e o x U :=
    fun x hx xm => (op_bound w hu hx).resolve_left
      (fun ux => read_no_back w xm (within_trans w mu ux))
  obtain ⟨x,y,z,i,a,l,j,t,k,hx,hy,hz,xm,ym,zm,yx,zx,zy,_,xx,ie,yy,le,zz,te,_,_,_,read⟩ :=
    op_trio_roots w two rows all apart dh first.2.2.1
  have triple : OPTrioWindow Q e o d U S :=
    ⟨x,y,z,i,a,l,j,t,k,hx,hy,hz,bound x hx xm,bound y hy ym,bound z hz zm,yx,zx,zy,xx,ie,
      yy,le,zz,te,op_trio_test w two pick read⟩
  exact ⟨⟨miss,fun no => (no triple).elim⟩,.inr triple⟩

/-- The cofactor bound fixes the whole search range. Construct
    one triple for every mark at once, or supply a unit mark. -/
theorem op_trio_window {S : X → Prop} {H L U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S H v)
    (dh : Within Q e o d H) (hl : rc_count Q e o L) (pow : rpow_at Q e o L H U)
    (pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q ∧ Within Q e o q L)
    (apart : ∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i) :
    ((∃ p, S p ∧ OPNestRead Q e o d b p e) ↔ ¬ OPTrioWindow Q e o d U S) ∧
    ((∃ p, S p ∧ OPNestRead Q e o d b p e) ∨ OPTrioWindow Q e o d U S) := by
  have choose : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q := by
    intro p sp
    obtain ⟨q,pq,_⟩ := pick p sp
    exact ⟨q,pq⟩
  refine op_trio_range w two prod dh (op_period_power_count w hl pow) choose apart ?_
  intro m B _ rows all
  refine op_delete_bound w hl rows ?_ pow
  intro r br
  obtain ⟨hr,p,q,sp,pq,rq,_⟩ := all r br
  obtain ⟨i,pi,il⟩ := pick p sp
  have ni : ¬ SameRow Q i o := by
    intro io
    obtain ⟨x,a,n,hx,_,_,_,xx,ae,px⟩ := pi.2.2
    exact roc_live w (count_mul w hx hx xx) ae ((am_zero w px).mpr (.inr io))
  exact within_trans w (divisor_within w hr.1 ni
    (cd_move w rq am_refl (op_nest_same w two am_refl pq pi))) il

#print axioms OPTrioWindow
#print axioms op_trio_miss
#print axioms op_trio_range
#print axioms op_trio_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
