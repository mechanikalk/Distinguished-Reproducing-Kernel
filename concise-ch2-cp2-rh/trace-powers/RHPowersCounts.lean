import RHPowersPrecision

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- A precision index j fixes k before any prime or target is given.
    At the resulting zero, 4D is smaller than every a with 1 ≤ j a. -/
theorem powers_counts (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ee : IntrinsicSum Q e e t) (cj : rc_count Q e o j) :
    ∃ l k, IntrinsicSum Q j j l ∧ rc_count Q e o k ∧ rpow_at Q e o t l k ∧
      ∀ p n s, PrimeEquation Q e o i p → NormAt Q e o p n → PrimeBand Q e o n s →
      ∃ r c z q h H m A, PrimeBand Q e o n r ∧ Critical Q e o r ∧
        Casimir Q e o r c ∧ IntrinsicSum Q c e z ∧ rpow_at Q e o p k q ∧
        PathTrace Q e o S K L z q o ∧ RadialGram Q e o true s r h ∧
        IntrinsicSum Q h h H ∧ IntrinsicSum Q H H m ∧
        am_mul Q e o j m A ∧ ro_less Q e o A e ∧
        ∀ a B y, am_mul Q e o j a B → ro_real_square Q e o y →
          IntrinsicSum Q e y B → ro_less Q e o m a := by
  obtain ⟨l,jj⟩ := (an_group w).reversible.toProbeSum.total j j
  obtain ⟨k,ck,pow,family⟩ := powers_family w hi eq k' l' ee (count_add w cj cj jj)
  refine ⟨l,k,jj,ck,pow,?_⟩
  intro p n s hp pn band
  obtain ⟨r,c,z,q,h,u,v,y,band',line,cs,shift,pq,path,dist,kh,uu,py,vy⟩ := family p n s hp pn band
  obtain ⟨H,m,A,hh,HH,jm,lt⟩ := powers_accuracy w ee cj jj pow kh uu py vy
  exact ⟨r,c,z,q,h,H,m,A,band',line,cs,shift,pq,path,dist,hh,HH,jm,lt,
    fun _ _ _ => powers_tolerance w cj jm lt⟩

#print axioms powers_counts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
