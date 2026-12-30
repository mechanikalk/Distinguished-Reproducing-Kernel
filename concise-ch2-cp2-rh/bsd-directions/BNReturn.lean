import BNCompare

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}


def BNResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BRResult Q e o K L ∧ ∀ i, Turn Q e o i →
    ∃ n p q j k l, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧
      IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
      IntrinsicSum Q e n q ∧ am_mul Q e o n n j ∧
      am_mul Q e o q j k ∧ IntrinsicSum Q q q l ∧
      (∀ d, rc_count Q e o d → ¬ SameRow Q d o →
        (∃ c W u, hs_cube Q e o d c ∧ IntrinsicSum Q W d o ∧ am_mul Q e o u n d) ∧
        ∀ c W u, hs_cube Q e o d c → IntrinsicSum Q W d o → am_mul Q e o u n d →
          BNFamily Q e o i p n q k d c W u ∧ BYFamily Q e o K L i p n q k d c u) ∧
      BNCompare Q e o i p n q j k l

theorem bn_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BNResult Q e o K L := by
  have prior := br_result w kc lc
  refine ⟨prior,?_⟩
  intro i hi
  obtain ⟨n,p,q,c,j,k,l,W,_,_,two,prime,ei,hp,pn,en,old,nn,qj,qq,Wn,_,_,
    all,_,_,_,_,gen,_,existsC,laws⟩ := prior.1.2 i hi
  refine ⟨n,p,q,j,k,l,two,prime,ei,hp,pn,en,nn,qj,qq,?_,?_⟩
  · intro d hd nd
    obtain ⟨⟨b,V,u,_,_,_,cube,Vd,un,_⟩,_⟩ := all d (zr_whole w (.inl hd)) nd
    refine ⟨⟨b,V,u,cube,Vd,un⟩,?_⟩
    intro C H U dc hd' hn
    exact ⟨bn_family w kc lc hi hp pn two en nn qj qq prime hd nd dc hd' hn,
      by_family w kc lc hi hp pn two en prime nn qj hd nd dc hn⟩
  refine bn_compare w kc lc hi hp pn two en nn qj qq prime old Wn gen existsC ?_
  intro C seq
  obtain ⟨_,s,qs,order,_⟩ := laws C seq
  exact ⟨s,qs,order⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bn_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BNResult Q e o K L ∧ hs_member K L (BNResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bn_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BNResult
#print axioms bn_result
#print axioms bn_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
