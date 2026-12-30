import BZaExchange
import BZaValueRows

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

/-- Multiply the readings at the same four entries. -/
def BZaTimes (Q : X → X → Prop) (e o : X) (F G : X → X → X → X → X → Prop)
    (a b c d s : X) : Prop :=
  ∃ u v, F a b c d u ∧ G a b c d v ∧ am_mul Q e o u v s

def BZaCol (Q : X → X → Prop) (e o p i a b c d s : X) : Prop :=
  BZaCell Q e o p a b c d i s

def BZaTrace (Q : X → X → Prop) (e o p a b c d s : X) : Prop :=
  BYzSum Q e o p (BZaCell Q e o p a b c d) s

theorem bza_times (w : rw_marked Q e o f M D P) (fdata : BZaRows Q e o p F₄)
    (gdata : BZaRows Q e o p G₄) : BZaRows Q e o p (BZaTimes Q e o F₄ G₄) := by
  refine ⟨?_,?_,?_⟩
  · intro a b c d ha hb hc hd
    obtain ⟨s,l⟩ := fdata.1 a b c d ha hb hc hd
    obtain ⟨t,r⟩ := gdata.1 a b c d ha hb hc hd
    have hs := fdata.2.1 _ _ _ _ _ ha hb hc hd l
    obtain ⟨v,st,_⟩ := am_total w (am_star_axis w (whole_real w hs)) t
    exact ⟨v,s,t,l,r,st⟩
  · rintro a b c d s ha hb hc hd ⟨u,v,l,r,uv⟩
    exact whole_mul w (fdata.2.1 _ _ _ _ _ ha hb hc hd l) (gdata.2.1 _ _ _ _ _ ha hb hc hd r) uv
  rintro a b c d A B C D x y ha hb hc hd hA hB hC hD aa bb cc dd ⟨_,_,l,r,uv⟩ ⟨_,_,l',r',st⟩
  exact am_congr w uv st
    (fdata.2.2 _ _ _ _ _ _ _ _ _ _ ha hb hc hd hA hB hC hD aa bb cc dd l l')
    (gdata.2.2 _ _ _ _ _ _ _ _ _ _ ha hb hc hd hA hB hC hD aa bb cc dd r r')

theorem bza_across (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) :
    BZaAcross Q e o p (BZaCell Q e o p) :=
  ⟨fun _ hi => bza_value w hp hi,fun _ _ _ _ => bza_cells w hp⟩

theorem bza_traces (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) :
    BZaRows Q e o p (BZaTrace Q e o p) :=
  bza_run w hp (bza_across w hp)

theorem bza_whole (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) (data : BZaRows Q e o p F₄)
    (read : BZaSum Q e o p F₄ v) : Whole Q e o v :=
  bo_signed w (byz_step w (bza_outer w hp data)) read

#print axioms BZaTimes
#print axioms BZaCol
#print axioms BZaTrace
#print axioms bza_times
#print axioms bza_across
#print axioms bza_traces
#print axioms bza_whole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
