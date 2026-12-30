import BPTangent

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


variable {Y W : X}

/-- A repeated contact comes with an actual rational point over a
    rational square distance. Every candidate slope has the same row. -/
def BPDouble (Q : X → X → Prop) (e o n c x y : X) : Prop :=
  ∃ m d z, ZRational Q e o m ∧ ZRational Q e o d ∧ ZRational Q e o z ∧
    BPLineAt Q e o n m d x y ∧ BPContact Q e o m x y ∧
    BPThird Q e o n c m d x x z ∧
    (∀ p, BPContact Q e o p x y → SameRow Q m p) ∧
    (∀ Z, BPThird Q e o n c m d x x Z → SameRow Q z Z) ∧
    ∀ t, IntrinsicSum Q z n t → ∃ v, ZRational Q e o v ∧ am_mul Q e o v v t

theorem bp_double (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y) (pt : FibrePoint Q e o c x y) :
    ((∃ m, BPContact Q e o m x y) ↔ ¬ SameRow Q y o) ∧
    (BPDouble Q e o n c x y ↔ ¬ SameRow Q y o) := by
  have live := fun {m} (h : BPContact Q e o m x y) => bp_contact_live w curve.1 pt h
  refine ⟨⟨fun ⟨_,h⟩ => live h,?_⟩,⟨?_,?_⟩⟩
  · intro ny
    obtain ⟨m,_,h,_⟩ := bp_slope_contact w rx ry ny
    exact ⟨m,h⟩
  · rintro ⟨_,_,_,_,_,_,_,h,_⟩
    exact live h
  intro ny
  have one := zr_whole w (.inl (count_one w))
  obtain ⟨m,rm,h,uniq⟩ := bp_slope_contact w rx ry ny
  obtain ⟨r,xr⟩ := (an_group w).reversible.toProbeSum.total x n
  have rr := zr_add w rx (zr_add w one one two) xr
  obtain ⟨g,mr,_⟩ := am_total w (zr_axis w rm) r
  obtain ⟨d,gd⟩ := (an_group w).reversible.onto g y
  have rd := zr_sub w ry (zr_mul w rm rr mr) gd
  have line : BPLineAt Q e o n m d x y := ⟨r,g,xr,mr,gd⟩
  obtain ⟨z,rz,third⟩ := bp_meet w kc lc hi hp pn two en curve rm rd rx rx line pt
    ⟨y,line,pt⟩ (.inr h)
  refine ⟨m,d,z,rm,rd,rz,line,h,third,uniq,fun _ => bp_third_unique w third,?_⟩
  intro t zt
  have nr := fun ro => ny ((bp_blank w curve rx pt xr).mpr ro)
  obtain ⟨s,rs,_⟩ := am_total w (zr_axis w rr) r
  obtain ⟨k,dd,_⟩ := am_total w (zr_axis w rd) d
  exact bp_square_distance w rr rd nr rs ((third.2.1 r r t s k xr xr zt rs).mpr dd) dd

#print axioms BPDouble
#print axioms bp_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
