import RHLocalDiamond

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

variable {S : X → Prop} {K L : X → X → X → Prop} {g h : X}

/-- On an adjoint pair the negative shift is a squared distance
    to the unit. Its zero case requires the root itself to be one. -/
theorem adjoint_shift (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a u) (au : am_mul Q e o a u n) (ex : IntrinsicSum Q e x a)
    (xd : NormAt Q e o x d) :
    (SplitAt Q e o n z a u ↔ IntrinsicSum Q d z o) ∧
    ((¬ SameRow Q a e) → ro_positive Q e o d) := by
  obtain ⟨y,sx,xy⟩ := id xd
  obtain ⟨l,ey⟩ := (an_group w).reversible.toProbeSum.total e y
  have lu := am_star_congr w (ap_star_add w am_star_one sx ex ey) sa am_refl
  have eu := (ag_rows w am_refl am_refl lu).mp ey
  exact ⟨split_defect w au ex eu xy,
    fun ne => endpoint_positive w (fun h => ne (am_rev ((rc_add_zero w h).mp ex))) xd⟩

/-- Independent local tests on the original cells. The roots are quantified
    inside the laws. Their existence for a concrete pair comes from the primes. -/
def LocalLaws (Q : X → X → Prop) (e o i : X) (S : X → Prop)
    (K L : X → X → X → Prop) : Prop :=
  (∀ a u n, Aligned Q e u → am_mul Q e o a u n →
    (∃ z, Aligned Q e z ∧ SplitAt Q e o n z a u ∧
      ∀ t, SplitAt Q e o n t a u → t=z) ∧
    (SplitAt Q e o n o a u ↔ SameRow Q a e ∨ SameRow Q u e)) ∧
  (∀ a u n x d z, am_star Q e o a u → am_mul Q e o a u n → IntrinsicSum Q e x a →
    NormAt Q e o x d → (SplitAt Q e o n z a u ↔ IntrinsicSum Q d z o) ∧
    ((¬ SameRow Q a e) → ro_positive Q e o d)) ∧
  (∀ p q n m b z t, PrimeEquation Q e o i p → PrimeEquation Q e o i q →
    NormAt Q e o p n → NormAt Q e o q m → am_mul Q e o q p b → Aligned Q e z → Aligned Q e t →
    ∃ T, LocalOffset Q e o S K L z t p b m T ∧ LocalOffset Q e o S K L t z q b n T ∧
      ∀ x u y v, SplitAt Q e o n z x u → SplitAt Q e o m t y v →
        am_star Q e o x u → am_star Q e o y v → TraceGap Q e o x u y v T) ∧
  ∃ p q n m b z t u v T,
      PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧ NormAt Q e o p n ∧
      NormAt Q e o q m ∧ (¬ SameRow Q n m) ∧ am_mul Q e o q p b ∧
      SplitAt Q e o n z p u ∧ SplitAt Q e o m t q v ∧ am_star Q e o p u ∧ am_star Q e o q v ∧
      LocalOffset Q e o S K L z t p b m T ∧ LocalOffset Q e o S K L t z q b n T ∧
      TraceGap Q e o p u q v T ∧ ¬ SameRow Q p q

theorem local_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    LocalLaws Q e o i S K L :=
  ⟨fun _ _ _ ru au => ⟨split_shift w pin ru au,split_boundary w au⟩,
    fun _ _ _ _ _ _ => adjoint_shift w,
    fun _ _ _ _ _ _ _ => local_diamond w pin hi eq k' l',local_witness w pin hi eq k' l'⟩

#print axioms adjoint_shift
#print axioms local_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
