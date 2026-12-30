import ParticleCovarianceReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f r t k : X}
variable {F' G' : X → X → Prop}

/-- A common vanishing frame row removes the ambiguity of the
    diagonal. Its two middle coefficients are sums, so knowing
    either frame row fixes the missing terms by cancellation. -/
theorem particle_probe_diagonal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (coupled : Coupling Q e o t K Φ) (other : Coupling Q e o t K Ψ)
    (diag : ∀ x z, Φ x x z ↔ Ψ x x z) :
    ((∀ y, Φ f y o) ∧ (∀ y, Ψ f y o) ∨ (∀ y, Φ e y o) ∧ (∀ y, Ψ e y o)) →
      ∀ x, Equivalent (Φ x) (Ψ x) := by
  have eq : Equivalent (fun x z => Φ x x z) (fun x z => Ψ x x z) := diag
  have recover : Equivalent (Φ f) (Ψ f) ∨ Equivalent (Φ e) (Ψ e) →
      ∀ x, Equivalent (Φ x) (Ψ x) := by
    intro row
    obtain ⟨_,a,i,j,u,v,d,b,c,fe,ff,iu,jv,cd⟩ :=
      particle_coupling_diagonal w kc lp two three select first second coupled
    obtain ⟨pe,A,I,J,U,V,D,B,C,ge,gf,IU,JV,ce⟩ :=
      particle_coupling_diagonal w kc lp two three select first second other
    have middle : SameRow Q i I ∧ SameRow Q j J := by
      rcases row with same | same
      · obtain ⟨uu,vv,_,_⟩ := particle_chart_unique w kc two three (other.2.1 f)
          (particle_chart_equiv ff same) gf
        obtain ⟨_,bb,cc,_⟩ := particle_chart_unique w kc two three pe.1
          (particle_chart_equiv cd eq) ce
        have law := an_group w
        exact ⟨law.cancel ((ag_rows w uu am_refl am_refl).mp (an_swap w iu)) (an_swap w IU) bb,
          law.cancel ((ag_rows w vv am_refl am_refl).mp (an_swap w jv)) (an_swap w JV) cc⟩
      obtain ⟨_,ii,jj,_⟩ := particle_chart_unique w kc two three (other.2.1 e)
        (particle_chart_equiv fe same) ge
      exact ⟨ii,jj⟩
    exact particle_coupling_recover w kc lp two three four select first second coupled other eq
      (particle_chart_rows w fe ⟨am_refl,middle.1,middle.2,am_refl⟩) ge
  have blank : ∀ x, (∀ y, Φ x y o) → (∀ y, Ψ x y o) → Equivalent (Φ x) (Ψ x) := by
    intro x left right y z
    exact ⟨fun yz => particle_section_rows w kc (other.2.1 x) (right y)
        (particle_section_single w kc two three (coupled.2.1 x) (left y) yz),
      fun yz => particle_section_rows w kc (coupled.2.1 x) (left y)
        (particle_section_single w kc two three (other.2.1 x) (right y) yz)⟩
  rintro (⟨left,right⟩ | ⟨left,right⟩)
  · exact recover (.inl (blank f left right))
  exact recover (.inr (blank e left right))

#print axioms particle_probe_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
