import OPSoloRow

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


/-- Keep the product of the residuals as a modulus, bounded by
    the mark product v. Each prime of the modulus must come from
    a retained reading. The same input works in every row. -/
def OPSoloPlan (Q : X → X → Prop) (e o d b v : X) (S : X → Prop) : Prop :=
  ∃ m z, rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ Within Q e o m v ∧
    rc_count Q e o z ∧ Smaller Q e o z m ∧
    (∀ c, CountPrime Q e o c → CountDvd Q e o c m →
      ∃ p q, S p ∧ OPNestRead Q e o d b p q ∧ CountDvd Q e o c q) ∧
    ∀ y i a, rc_count Q e o y → CongruentCount Q e o m y z →
      am_mul Q e o y y i → IntrinsicSum Q i e a →
      ∀ p r, S p → SameRow Q p r → OPSoloRow Q e o d r y a

/-- A prime in a common divisor of the new cofactor and the
    previous product would occur in two different marked rows. -/
theorem op_solo_coprime {S : X → Prop} (w : rw_marked Q e o f M D P)
    (nq : ¬ SameRow Q q o)
    (support : ∀ c, CountPrime Q e o c → CountDvd Q e o c m →
      ∃ p r, S p ∧ OPNestRead Q e o d b p r ∧ CountDvd Q e o c r)
    (apart : ∀ p r, S p → OPNestRead Q e o d b p r → CountCoprime Q e o q r) :
    CountCoprime Q e o q m := by
  intro x hx xq xm
  rcases hs_row_cases w x e with xe|ne
  · exact xe
  have nx : ¬ SameRow Q x o := by
    obtain ⟨_,_,xy⟩ := xq
    exact fun xo => nq ((am_zero w xy).mpr (.inl xo))
  obtain ⟨c,hc,cx⟩ := count_prime_factor w hx nx ne
  obtain ⟨p,r,sp,pr,cr⟩ := support c hc (cd_trans w cx xm)
  exact (hc.2.2.1 (apart p r sp pr c hc.1 (cd_trans w cx xq) cr)).elim

/-- Read the constructed row at its bounded representative. -/
theorem op_solo_apply {S : X → Prop} (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S h v) (ready : OPSoloPlan Q e o d b v S) :
    OPSoloWindow Q e o d v S := by
  obtain ⟨m,z,hm,nm,mv,hz,zm,_,all⟩ := ready
  obtain ⟨i,_,zz⟩ := cd_mul w hz hz
  obtain ⟨a,ie⟩ := (an_group w).reversible.toProbeSum.total i e
  have zv := (op_bound w (op_row_counts w prod).2 hz).resolve_left
    fun vz => read_no_back w zm (within_trans w mv vz)
  exact ⟨z,i,a,hz,zv,zz,ie,fun p sp => all z i a hz (residue_refl w hz hm nm) zz ie p p sp am_refl⟩

#print axioms OPSoloPlan
#print axioms op_solo_coprime
#print axioms op_solo_apply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
