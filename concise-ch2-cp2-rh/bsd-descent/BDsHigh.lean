import BDsFilter
import BDsHarmonic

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- A signed total breaks the linear bound at a positive index i
    with r i ≤ n. k can have either sign. -/
def BDsHigh (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (r n k c : X) : Prop :=
  ∃ i j v x y, rc_count Q e o i ∧ ¬ SameRow Q i o ∧
    am_mul Q e o r i j ∧ Within Q e o j n ∧ BOTotal Q e o F i v ∧
    am_mul Q e o k v x ∧ am_mul Q e o c i y ∧ Smaller Q e o y x

theorem bds_bound (w : rw_marked Q e o f M D P)
    (hx : Whole Q e o x) (hy : rc_count Q e o y) :
    Smaller Q e o y x ∨ Within Q e o x y := by
  rcases hx with hx|⟨a,ha,ax⟩
  · obtain ⟨b,hb,xb|yb⟩ := rc_distance w hx hy
    · exact .inr ⟨b,hb,xb⟩
    rcases hs_row_cases w b o with bo|nb
    · exact .inr ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
        (am_rev ((rc_add_zero w bo).mp yb))⟩
    exact .inl ⟨b,hb,nb,yb⟩
  exact .inr (within_trans w ⟨a,ha,an_swap w ax⟩
    ⟨y,hy,((an_group w).reversible.toProbeSum.zero (ra_origin w) y).1⟩)

theorem bds_endpoint (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (hc : rc_count Q e o c) (hi : rc_count Q e o i)
    (ri : am_mul Q e o r i j) (jn : Within Q e o j n)
    (read : BOTotal Q e o F i v) (kv : am_mul Q e o k v x)
    (ci : am_mul Q e o c i y) :
    BDsHigh Q e o F r n k c ∨ Within Q e o x y := by
  have hx := whole_mul w hk (bo_signed w (bo_sum_data w data) read) kv
  rcases bds_bound w hx (count_mul w hc hi ci) with large|ok
  · refine .inl ⟨i,j,v,x,y,hi,?_,ri,jn,read,kv,ci,large⟩
    intro io
    have xo := (am_zero w kv).mpr (.inr (bk_empty w io read))
    have yo := (am_zero w ci).mpr (.inr io)
    exact read_no_back w large ⟨o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr (am_trans xo (am_rev yo))⟩
  exact .inr ok

/-- Small spacings other than one cannot survive the exclusion. -/
theorem bds_beyond (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (cover : BACovers Q e o r t)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (ne : ¬ SameRow Q m e)
    (keep : BSpAvoid Q e o t m) : Within Q e o r m := by
  obtain ⟨a,ha,ra|ma⟩ := rc_distance w hr hm
  · exact ⟨a,ha,ra⟩
  obtain ⟨p,hp,pm⟩ := count_prime_factor w hm nm ne
  exact (keep p hp pm (cd_trans w pm (cover m hm nm ⟨a,ha,ma⟩))).elim

#print axioms BDsHigh
#print axioms bds_bound
#print axioms bds_endpoint
#print axioms bds_beyond
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
