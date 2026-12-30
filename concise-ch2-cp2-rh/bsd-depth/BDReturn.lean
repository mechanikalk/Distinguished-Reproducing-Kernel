import BMReturn
import BDLaw
import BDRange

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


/-- Start with the two tables. No external choice of scalar,
    curve, sign, generator, prime, graph or coefficient is needed. -/
def BDResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BMResult Q e o K L ∧
  (∀ x, Aligned Q e x → ∃ y u z, BDRead Q e o x y u z) ∧
  ∀ i, Turn Q e o i →
    ∃ n p q c j k, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ IntrinsicSum Q e i p ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
      hs_cube Q e o n c ∧ BSDCubic Q e o K L i p n c ∧
      am_mul Q e o n n j ∧ IntrinsicSum Q j j k ∧
      (∃ C, HVSequence Q e o i p C) ∧
      ∀ C, HVSequence Q e o i p C →
        BDLaw Q e o K L i p c j C ∧
        ∃ x y z, BDRoots Q e o K L C j x y z ∧
          IntrinsicSum Q q z o ∧ BDRange Q e o i n q k z

theorem bd_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BDResult Q e o K L := by
  have old := bm_result w kc lc
  refine ⟨old,fun _ rx => bd_read w rx,?_⟩
  intro i hi
  obtain ⟨n,p,q,c,j,_,_,two,prime,ei,hp,pn,en,cube,curve,nn,_,_,_,_,_,_,existsC,laws⟩ :=
    old.2 i hi
  obtain ⟨k,jj⟩ := (an_group w).reversible.toProbeSum.total j j
  refine ⟨n,p,q,c,j,k,two,prime,ei,hp,pn,en,cube,curve,nn,jj,existsC,?_⟩
  intro C seq
  have law := bd_law w kc lc hi hp pn seq two en nn ei curve (laws C seq).1
  obtain ⟨x,y,z,roots⟩ := bd_roots w kc lc hi hp pn seq two en nn
  have order := (bd_order w hi hp pn seq two en nn roots.1).mpr am_refl
  have qz := (bm_zero w hi hp pn seq en (bd_axis w roots.1).2.2.2).mp order
  exact ⟨law,x,y,z,roots,qz,bd_range w hi two en nn jj qz⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bd_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BDResult Q e o K L ∧ hs_member K L (BDResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bd_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BDResult
#print axioms bd_result
#print axioms bd_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
