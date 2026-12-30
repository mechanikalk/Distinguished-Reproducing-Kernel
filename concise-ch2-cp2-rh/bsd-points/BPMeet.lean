import BPThird
import BPRepeat
import BPSlope

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B R S U V W Y Z : X}

/-- Two distinct readings of the line determine a third rational
    point. If the abscissas agree, use the independent contact reading. -/
theorem bp_meet (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (rm : ZRational Q e o m) (rd : ZRational Q e o d)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (line : BPLineAt Q e o n m d x Y) (pt : FibrePoint Q e o c x Y)
    (second : BPCut Q e o n c m d y)
    (test : ¬ SameRow Q x y ∨ BPContact Q e o m x Y) :
    ∃ z, ZRational Q e o z ∧ BPThird Q e o n c m d x y z := by
  have grp := an_group w
  have one := zr_whole w (.inl (count_one w))
  have rn := zr_add w one one two
  have rq := zr_axis w (zr_add w one rn en)
  obtain ⟨u,mm,_⟩ := am_total w (zr_axis w rm) m
  obtain ⟨k,dd,_⟩ := am_total w (zr_axis w rd) d
  obtain ⟨v,md,_⟩ := am_total w (zr_axis w rm) d
  have rv := am_closed w md (zr_axis w rd)
  obtain ⟨j,rj,vv,_⟩ := ah_sum w rv rv
  have ru := am_closed w mm (zr_axis w rm)
  obtain ⟨a,ea⟩ := grp.reversible.onto e x
  obtain ⟨b,eb⟩ := grp.reversible.onto e y
  have ra := zr_axis w (zr_sub w rx one ea)
  have rb := zr_axis w (zr_sub w ry one eb)
  obtain ⟨r,_,qa,_⟩ := ah_sum w rq ra
  obtain ⟨s,rs,qb,_⟩ := ah_sum w rq rb
  obtain ⟨A,_,left⟩ := bp_column w rq ru rj ra qa
  obtain ⟨B,_,right⟩ := bp_column w rq ru rj rb qb
  have hit := (bp_cut w kc lc hi hp pn two en curve mm md vv dd ea left).mp ⟨Y,line,pt⟩
  have other := (bp_cut w kc lc hi hp pn two en curve mm md vv dd eb right).mp second
  obtain ⟨h,ab⟩ := grp.reversible.toProbeSum.total a b
  obtain ⟨t,ht⟩ := grp.reversible.onto h u
  refine bp_third w kc lc hi hp pn two en curve rm rd rx ry mm md vv dd ea eb left qb ab ht hit ?_
  rcases (bp_root w left right ab ht rs hit).mp other with eq|st
  · have xy := grp.single ((ag_rows w am_refl eq am_refl).mp ea) eb
    have contact := test.resolve_left (fun ne => ne xy)
    have ah := (ag_rows w am_refl (am_rev eq) am_refl).mp ab
    have prod := (bp_repeat w two en mm md vv ea line left ah ht).mp contact
    exact am_move w prod (grp.single ((ag_rows w am_refl eq am_refl).mp qa) qb) am_refl am_refl
  exact st

/-- A rational line through the two points exists and is fixed by
    incidence alone, including its intercept on the anchor vertical. -/
def BPSecant (Q : X → X → Prop) (e o n c x y u v : X) : Prop :=
  ∃ m d z, ZRational Q e o m ∧ ZRational Q e o d ∧ ZRational Q e o z ∧
    BPLineAt Q e o n m d x y ∧ BPLineAt Q e o n m d u v ∧
    BPThird Q e o n c m d x u z ∧
    (∀ p q, BPLineAt Q e o n p q x y → BPLineAt Q e o n p q u v →
      SameRow Q m p ∧ SameRow Q d q) ∧
    ∀ Z, BPThird Q e o n c m d x u Z → SameRow Q z Z

theorem bp_secant (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y) (pt : FibrePoint Q e o c x y)
    (ru : ZRational Q e o u) (rv : ZRational Q e o v) (other : FibrePoint Q e o c u v)
    (ne : ¬ SameRow Q x u) : BPSecant Q e o n c x y u v := by
  have one := zr_whole w (.inl (count_one w))
  obtain ⟨m,d,rm,rd,left,right,uniq⟩ := bp_slope w (zr_add w one one two) rx ry ru rv ne
  obtain ⟨z,rz,third⟩ := bp_meet w kc lc hi hp pn two en curve rm rd rx ru left pt
    ⟨v,right,other⟩ (.inl ne)
  exact ⟨m,d,z,rm,rd,rz,left,right,third,uniq,fun _ => bp_third_unique w third⟩

#print axioms bp_meet
#print axioms BPSecant
#print axioms bp_secant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
