import RHIncidenceTests
import RHIncidenceCoverage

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- For the two paths, the entrywise test is exactly the old
    comparison condition. Neither implication uses geometry. -/
theorem incidence_return :
    PathReturn Q e a b ↔ Contact.Paired Q (ContactPath Q e a) (ContactPath Q e b) := by
  constructor
  · rintro ⟨left,right,same⟩
    refine ⟨⟨?_,?_,fun h => h.1⟩,⟨?_,?_,fun h => h.1⟩,fun h k => same _ _ _ _ h k⟩
    · intro x
      obtain ⟨u,_,xu,_⟩ := left x
      exact ⟨u,xu⟩
    · intro x
      obtain ⟨u,_,ux,_⟩ := right x
      exact ⟨u,ux⟩
    · intro x
      obtain ⟨_,v,_,xv⟩ := left x
      exact ⟨v,xv⟩
    intro x
    obtain ⟨_,v,_,vx⟩ := right x
    exact ⟨v,vx⟩
  intro p
  refine ⟨?_,?_,fun _ _ _ _ h k => p.2.2 h k⟩
  · intro x
    obtain ⟨u,xu⟩ := p.1.1 x
    obtain ⟨v,xv⟩ := p.2.1.1 x
    exact ⟨u,v,xu,xv⟩
  intro x
  obtain ⟨u,ux⟩ := p.1.2.1 x
  obtain ⟨v,vx⟩ := p.2.1.2.1 x
  exact ⟨u,v,ux,vx⟩

/-- The direction reconstructed from tests is always contained in (4). -/
theorem incidence_along (h : PathAxis Q e x) : Contact.A Q e x := by
  rcases h with z|⟨a,_,_,ea,ax⟩
  · exact .inr (fun ⟨t,_,xt⟩ => z t xt)
  exact (ax.1 e).mp ((ea.1 e).mp (.inl (fun _ => Iff.rfl)))

/-- The original two-step condition now follows by specializing
    explicit paths. This direction does not assume a solution. -/
theorem incidence_roots (axis : ∀ x, Contact.A Q e x → PathAxis Q e x) :
    ∀ x, Contact.A Q e x ↔ (Origin Q x ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u x) := by
  intro x
  constructor
  · intro ex
    rcases axis x ex with z|⟨a,b,r,ea,ax⟩
    · exact .inl z
    exact .inr ⟨_,_,a,incidence_return.mp r,ea,ax⟩
  rintro (z|⟨H,G,u,p,eu,ux⟩)
  · exact .inr (fun ⟨t,_,xt⟩ => z t xt)
  exact (p.1.2.2 ux e).mp ((p.1.2.2 eu e).mp (.inl (fun _ => Iff.rfl)))

/-- Conversely, the solution supplies both images of the same
    reference. No specific change has to be encoded or chosen. -/
theorem incidence_axis (s : rax_solution Q e K L) (loop : Q e e) :
    ∀ x, Contact.A Q e x ↔ PathAxis Q e x := by
  obtain ⟨cells,_⟩ := recovery_tests.mp ⟨loop,K,L,s⟩
  have sym := (self_return_iff.mp cells).1
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have cover := incidence_identity w
  intro x
  refine ⟨?_,incidence_along⟩
  intro ex
  rcases (recovery_axis cells x).mp ex with z|⟨H,G,a,p,ea,ax⟩
  · exact .inl z
  obtain ⟨b,eb⟩ := p.2.1.1 e
  exact .inr ⟨a,b,incidence_return.mpr (incidence_pair sym cover p ea eb),
    incidence_lift p ea ea (cover e),incidence_lift p ea ax (cover a)⟩

#print axioms incidence_return
#print axioms incidence_along
#print axioms incidence_roots
#print axioms incidence_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
