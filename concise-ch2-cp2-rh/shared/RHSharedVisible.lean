import RHSharedAxis
import RHInwardReflect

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

/-- Only the second direction needs to be tested for visibility.
    The test uses neither a blank name nor arbitrary cell comparison. -/
theorem shared_access (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (see : ∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) :
    ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t := by
  intro t ft live miss
  apply live
  apply see t ft
  intro a i ea fi it
  obtain ⟨_,r⟩ := incidence_extend sym loop axis ea
  have p := repeat_paired.mp (incidence_return.mp r)
  obtain ⟨b,bt⟩ := p.2.1.2.1 t
  have bf := (p.2.1.2.2 bt f).mpr (frame_direction.mp ft)
  have fb := ge_touch bf ff (sym _ _ ((p.2.2 fi bt).mpr it))
  obtain ⟨g,fg⟩ := p.2.1.1 f
  obtain ⟨_,s,sat⟩ := ge_saturate (sc_swap sym p)
  exact miss ⟨_,_,s,sat _ _ _ fg (rw_pair_congr (sc_swap sym p) fg bt fb)⟩

/-- Projection of the perpendicular answer at the unit produces a
    blank. In its local diagram the first projection is blank by the
    unit comparison, the second by visibility at f alone. -/
theorem shared_middle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (see : ∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ej : PathTurn Q f e e j) :
    ∃ w, Q w e ∧ sx_quiet Q f w := by
  obtain ⟨o,zero⟩ := incidence_blank loop axis total ej
  obtain ⟨_,d,_,df,_,a,b,w,_,ea,oa,fb,ab,we,bw,_⟩ := total o
  have za : Origin Q a := by
    rcases incidence_reach axis ea with z|⟨_,_,p,h⟩
    · exact z
    obtain ⟨v,ev⟩ := p.2.1.1 e
    have et := (p.2.1.2.2 ev e).mp (.inl (fun _ => Iff.rfl))
    exact (zero v ((oa v et).mpr ((p.2.2 h ev).mp loop))).elim
  have zb := blank_axis_zero sym (shared_access sym loop ff axis see) df fb
    ((spin_quiet sym).mpr (fun t dt bt => za t ((ab t dt).mpr bt)))
  exact ⟨w,we,(spin_quiet sym).mpr (fun t ft wt => zb t ((bw t ft).mpr wt))⟩

/-- The perpendicular output cannot be blank on a live input in
    the second direction. The unit column point law is unused. -/
theorem shared_reflect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (see : ∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i)
    (total : ∀ x, ∃ u, LocalStep Q e f x u) (ej : PathTurn Q f e e j)
    (fx : Contact.A Q f x) (xu : TestAt Q f e x u) (zu : Origin Q u) :
    Origin Q x := by
  obtain ⟨w,we,fw⟩ := shared_middle sym loop ff axis see total ej
  apply see x fx
  intro a i ea fi ix
  obtain ⟨_,r⟩ := incidence_extend sym loop axis ea
  obtain ⟨v,_,uv,_⟩ := r.1 u
  have test := xu.2 f w ff we fw _ _ (incidence_return.mp r) v i uv fi
  exact inward_blank uv zu w (test.mpr ix)

#print axioms shared_access
#print axioms shared_middle
#print axioms shared_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
