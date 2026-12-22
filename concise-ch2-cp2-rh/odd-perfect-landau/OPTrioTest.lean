import OPTrioBelow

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


variable {S : X → Prop}

/-- A unit cofactor prevents any triple from passing. -/
theorem op_trio_unit (w : rw_marked Q e o f M D P)
    (unit : ∃ p, S p ∧ OPNestRead Q e o d b p e) : ¬ OPTrioTest Q e o d a j k S := by
  rintro test
  obtain ⟨p,sp,hp,he,x,i,n,hx,_,dx,xp,xx,ie,pe⟩ := unit
  obtain ⟨r,hr,each⟩ := test p sp x i n hx dx xp xx ie ⟨e,he,pe⟩
  obtain ⟨rx,rn,_⟩ := (each r hr.1).mpr (cd_self w hr.1)
  obtain ⟨v,hv,rv⟩ := (op_trio_below w hp hx xp xx ie he pe hr.1).mp ⟨rx,rn⟩
  exact hr.2.2.1 (factor_one w hr.1 hv rv).1

/-- Conversely, every exact recovery gives a test on norms
    alone. Replacing the representatives does not change it. -/
theorem op_trio_test (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q)
    (read : ∀ p q, S p → OPNestRead Q e o d b p q →
      ∃ r, CountDvd Q e o r m ∧ OPTrioExact Q e o q a j k r) :
    OPTrioTest Q e o d a j k S := by
  intro p sp x i n hx dx xp xx ie pn
  obtain ⟨q,pq⟩ := pick p sp
  obtain ⟨r,_,hr,_,_,each⟩ := read p q sp pq
  obtain ⟨hp,hq,y,c,t,hy,_,dy,yp,yy,ce,py⟩ := pq
  obtain ⟨v,hv,pv⟩ := pn
  have qv := op_nest_threshold_unique w two hp am_refl hy dy yp yy ce hq py hx dx xp xx ie hv pv
  have same := am_move w pv am_refl (am_rev qv) am_refl
  refine ⟨r,hr,?_⟩
  intro u hu
  have below := op_trio_below w hp hx xp xx ie hq same hu
  constructor
  · rintro ⟨ux,un,rest⟩
    exact (each u hu).mp ⟨below.mp ⟨ux,un⟩,rest⟩
  intro ur
  obtain ⟨uq,rest⟩ := (each u hu).mpr ur
  exact ⟨(below.mpr uq).1,(below.mpr uq).2,rest⟩

#print axioms op_trio_unit
#print axioms op_trio_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
