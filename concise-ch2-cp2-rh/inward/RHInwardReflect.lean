import RHInwardBlank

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

/-- In the diagram at the blank, the two projections are both
    blank. The second follows from visibility, without testing a
    second direction for two-step returns. -/
theorem inward_middle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (detect : ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i)
    (zero : Origin Q o) (step : LocalStep Q e f o r) :
    ∃ w, Q w e ∧ sx_quiet Q f w := by
  obtain ⟨d,_,df,_,a,b,w,_,ea,oa,fb,ab,we,bw,_⟩ := step
  have za : Origin Q a := by
    rcases incidence_reach axis ea with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,ev⟩ := p.2.1.1 e
    have et := (p.2.1.2.2 ev e).mp (.inl (fun _ => Iff.rfl))
    exact (zero v ((oa v et).mpr ((p.2.2 h ev).mp loop))).elim
  have reach := inward_access sym loop axis zero ff detect
  have zb := blank_axis_zero sym reach df fb ((spin_quiet sym).mpr
    (fun t dt bt => za t ((ab t dt).mpr bt)))
  exact ⟨w,we,(spin_quiet sym).mpr (fun t ft wt => zb t ((bw t ft).mpr wt))⟩

/-- Read the perpendicular test against the single contact from
    the blank diagram. A blank output then detects a blank input. -/
theorem inward_reflect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (detect : ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ej : PathTurn Q f e e j)
    (fx : Contact.A Q f x) (xu : TestAt Q f e x u) (zu : Origin Q u) :
    Origin Q x := by
  obtain ⟨o,zero⟩ := incidence_blank loop axis total ej
  obtain ⟨_,step⟩ := total o
  obtain ⟨w,we,fw⟩ := inward_middle sym loop ff axis detect zero step
  apply detect f x f u ff fx zu
  apply (incidence_match sym loop axis).mp
  intro H G p i j fi _
  obtain ⟨v,uv⟩ := p.1.1 u
  have z := (sc_origin (repeat_paired.mp p) uv).mp zu
  have test := xu.2 f w ff we fw H G p v i uv fi
  exact ⟨fun ix => (z w (test.mpr ix)).elim,fun ju => (zu j (sym _ _ ju)).elim⟩

#print axioms inward_middle
#print axioms inward_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
