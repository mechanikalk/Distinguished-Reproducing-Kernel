import RHIncidenceMatch
import RHCancelCriterion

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

/-- One output at e suffices to construct the blank. We do not
    require the perpendicular test to reflect a blank output. -/
theorem incidence_blank (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (total : ∀ x, ∃ u, LocalStep Q e f x u)
    (ej : PathTurn Q f e e j) : ∃ o, Origin Q o := by
  obtain ⟨o,eo,jo⟩ := step_project total j
  refine ⟨o,?_⟩
  rcases incidence_reach axis eo with z|⟨_,_,p,h⟩
  · exact z
  obtain ⟨v,ev⟩ := p.2.1.1 e
  have a := (p.2.1.2.2 ev e).mp (.inl (fun _ => Iff.rfl))
  exact (ej.1 v a ((jo v a).mpr ((p.2.2 h ev).mp loop))).elim

/-- Direction recovery at the two marks forces the intermediate
    point of a blank evaluation to meet e while missing f. -/
theorem incidence_middle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (other : ∀ x, Contact.A Q f x → PathAxis Q f x)
    (zero : Origin Q o) (step : LocalStep Q e f o r) :
    ∃ w, Q w e ∧ sx_quiet Q f w := by
  obtain ⟨d,_,df,_,a,b,w,_,ea,oa,fb,ab,we,bw,_⟩ := step
  have za : Origin Q a := by
    rcases incidence_reach axis ea with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,ev⟩ := p.2.1.1 e
    have et := (p.2.1.2.2 ev e).mp (.inl (fun _ => Iff.rfl))
    exact (zero v ((oa v et).mpr ((p.2.2 h ev).mp loop))).elim
  have zb : Origin Q b := by
    rcases incidence_reach other fb with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,dv⟩ := p.2.1.1 d
    have dt := (p.2.1.2.2 dv d).mp (.inl (fun _ => Iff.rfl))
    exact (za v ((ab v dt).mpr ((p.2.2 h dv).mp (sym _ _ df)))).elim
  exact ⟨w,we,(spin_quiet sym).mpr (fun t ft wt => zb t ((bw t ft).mpr wt))⟩

/-- Blank reflection on the second direction is forced. Neither
    point recognition nor preservation under the step is used. -/
theorem incidence_reflect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (other : ∀ x, Contact.A Q f x → PathAxis Q f x)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ej : PathTurn Q f e e j)
    (fx : Contact.A Q f x) (xu : TestAt Q f e x u) (zu : Origin Q u) :
    Origin Q x := by
  obtain ⟨o,zero⟩ := incidence_blank loop axis total ej
  obtain ⟨_,step⟩ := total o
  obtain ⟨w,we,fw⟩ := incidence_middle sym loop axis other zero step
  rcases incidence_reach other fx with z|⟨H,G,p,h⟩
  · exact z
  obtain ⟨i,fi⟩ := p.2.1.1 f
  obtain ⟨v,uv⟩ := p.2.1.1 u
  have q := sc_swap sym (repeat_paired.mp p)
  have vw := (xu.2 f w ff we fw G H (repeat_paired.mpr q) v i uv fi).mpr
    (sym _ _ ((p.2.2 h fi).mp ff))
  exact ((sc_origin q uv).mp zu w vw).elim

#print axioms incidence_blank
#print axioms incidence_middle
#print axioms incidence_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
