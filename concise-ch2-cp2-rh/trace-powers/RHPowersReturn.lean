import RHApproachAll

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

/-- The same local input as polar_select. First prove the statements
    and recover the input. Record the joint result only afterwards. -/
theorem powers_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ K L, rax_solution Q e K L ∧
    let result :=
      ((∃ x y, Q x y) ∧
        (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
          ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
        (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
          ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
            (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ∧
      PowerConclusions Q e K L ∧ (∀ Z, Z ↔ hs_member K L Z) ∧
      ∀ F : X → X → X → Prop, F = K ∨ F = L →
      let R := ContactLevel (Links F)
      let restored := (∃ x y, R x y) ∧
            (∀ x k t, R k t ↔ ∃ o d z, Origin R o ∧
              ActiveLink R x k d o ∧ ActiveLink R d o x z ∧ R t z) ∧
            (∀ e x, R e e → Contact.A R e x → ∃ U, (SameViews R U ∨ ∀ i j, ¬ U i j) ∧
              ∀ S, SameViews R S → ∀ a, Contact.A R e a →
                (S x a ↔ ReadThrough R U (ReadThrough R S U) e a))
      Equivalent Q R ∧ R e e ∧ rax_solution R e K L ∧
      restored ∧ PowerConclusions R e K L ∧
      hs_member K L (restored ∧ PowerConclusions R e K L ∧ ∀ Z, Z ↔ hs_member K L Z)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  refine ⟨_,_,sol,?_⟩
  intro result
  have proved : result := ⟨polar_recover sol ee,powers_solution sol,hs_member_rule sol,powers_face sol ee⟩
  exact ⟨proved,(hs_member_rule sol _).mp proved⟩

/-- One selected model reaches every positive tolerance throughout
    each adjoint band. At the repeated-root endpoint this happens
    even though no finite word has zero trace there. -/
theorem powers_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
    Q e e ∧ rax_solution Q e K L ∧ PowerConclusions Q e K L ∧
    ∃ o, Origin Q o ∧
      let result :=
        (∃ i, Turn Q e o i) ∧ ∀ i, Turn Q e o i →
        let S := Gaussian Q e o i
        (∀ p n s, PrimeEquation Q e o i p → NormAt Q e o p n → PrimeBand Q e o n s →
          TraceApproach Q e o S K L s ∧ TraceDecay Q e o S K L s) ∧
        ∃ p μ α β γ s a d, IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧
          NormAt Q e o p μ ∧ RadiusScale Q e o α β γ μ ∧
          IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧ am_mul Q e o i α d ∧ NormAt Q e o d γ ∧
          PrimeBand Q e o μ s ∧ Critical Q e o s ∧
          TraceApproach Q e o S K L s ∧ TraceDecay Q e o S K L s ∧
          ∀ c z q h, Casimir Q e o s c → IntrinsicSum Q c e z →
            PathTrace Q e o S K L z q h → ¬ SameRow Q h o
      result ∧ hs_member K L result := by
  obtain ⟨X,Q,e,_,_,ee,sol,cover⟩ := approach_witness
  obtain ⟨K,L,pair,⟨_,powers,_⟩,_⟩ := (powers_return (polar_recover sol ee)).2 e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp pair)
  refine ⟨X,Q,e,K,L,ee,pair,powers,o,ra_origin w,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule pair _).mp out⟩
  refine ⟨turn_exists w,?_⟩
  intro i hi S
  have eq : ∀ x, S x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  have all (p n s : X) := approach_every w hi eq k' l' (p:=p) (n:=n) (s:=s)
    (cover o (ra_origin w))
  obtain ⟨p,n,ei,two,⟨a,pa,prod⟩,atom⟩ := first_atom w hi
  obtain ⟨α,β,γ,μ,scale⟩ := radius_scale w
  have pn : NormAt Q e o p μ := ⟨a,pa,am_move w prod am_refl am_refl ((an_group w).single two scale.1)⟩
  have hp := (prime_iff_atom w hi).mpr atom
  obtain ⟨s,b,d,_,_,_,_,sb,bd,ia,dn,_,_,_,_,_,_,band,line,exclude⟩ :=
    powers_edge w hi eq k' l' scale
  obtain ⟨near,decay⟩ := all p μ s hp pn band
  exact ⟨all,p,μ,α,β,γ,s,b,d,ei,hp,pn,scale,sb,bd,ia,dn,band,line,near,decay,exclude⟩

#print axioms powers_return
#print axioms powers_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
