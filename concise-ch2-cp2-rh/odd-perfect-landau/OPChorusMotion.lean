import OPChorusHit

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

variable {K L : X → X → X → Prop}

/-- Construct both square hits. For every choice of their representatives,
    divisibility reads primality and both face tests on the original motion. -/
theorem op_chorus_motion (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i) :
    ∀ d b T a c j m z V v p q r h, IntrinsicSum Q e e d → rc_count Q e o b →
      OPChorusEntry Q e o d b T a c j m z V v p q →
      OPChorusEntry Q e o d b T a c j m z V v r h → CountCoprime Q e o q h →
      OPChorusHit Q e o d j m z p q ∧ OPChorusHit Q e o d j m z r h ∧
      ∃ x y n A B, rc_count Q e o x ∧ Smaller Q e o b x ∧ Smaller Q e o a x ∧ Within Q e o x c ∧
        CountDvd Q e o d x ∧ am_mul Q e o x x y ∧ IntrinsicSum Q y e n ∧ am_mul Q e o p q n ∧
        OPColumnReturn Q e i x n ∧ (¬ SameRow Q n o) ∧ OPFirstRow Q e o i x p ∧
        pmv_pair Q A B ∧ A e p ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
        RowMoved Q (rc_count Q e o) A n ∧
        ∀ t s, OPChorusHit Q e o d j m z p t → OPChorusHit Q e o d j m z r s →
          (CountPrime Q e o n ↔ CountDvd Q e o t s) ∧
          (OPCompactMark Q K x p A ↔ CountDvd Q e o t s) ∧
          (OPPartnerMark Q e o L x A ↔ CountDvd Q e o t s) := by
  intro d b T a c j m z V v p q r h two hb left right cop
  obtain ⟨x,y,n,hx,bx,ax,xc,dx,xp,xx,ye,pq⟩ := left.2.2.1
  have nx : ¬ SameRow Q x o := fun xo => read_no_back w bx
    ⟨b,hb,(ag_rows w (am_rev xo) am_refl am_refl).mp
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1⟩
  have first := (op_chorus_hit w left).1
  have second := (op_chorus_hit w right).1
  have test := op_chorus_compare w left right cop first second
  obtain ⟨col,live,mark,prime,A,B,pair,ep,imm,hit,cm,pm⟩ :=
    op_many_mark w kr lr hi two hx nx dx xx ye left.1.1 xp left.1.2.1 pq test
  refine ⟨first,second,x,y,n,A,B,hx,bx,ax,xc,dx,xx,ye,pq,col,live,mark,pair,ep,imm,hit,?_⟩
  intro t s pt rs
  have change := test.trans (op_chorus_compare w left right cop pt rs).symm
  exact ⟨prime.trans change,cm.trans change,pm.trans change⟩

#print axioms op_chorus_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
