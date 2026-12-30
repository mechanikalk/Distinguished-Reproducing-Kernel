import BZaShift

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

variable {t₁ C' D' : X}

/-- Move a coefficient a by t copies of b. -/
def BZaRise (Q : X → X → Prop) (e o t a b c : X) : Prop :=
  ∃ r, am_mul Q e o t b r ∧ IntrinsicSum Q a r c

theorem bza_rise (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t)
    (_ha : Whole Q e o a) (_hb : Whole Q e o b) :
    ∃ c, BZaRise Q e o t a b c := by
  obtain ⟨r,tb,_⟩ := am_total w (cd_axis w ht) b
  obtain ⟨c,ar⟩ := (an_group w).reversible.toProbeSum.total a r
  exact ⟨c,r,tb,ar⟩

theorem bza_rise_whole (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t)
    (ha : Whole Q e o a) (hb : Whole Q e o b)
    (ac : BZaRise Q e o t a b c) : Whole Q e o c := by
  obtain ⟨_,tb,ar⟩ := ac
  exact whole_add w ha (whole_mul w (.inl ht) hb tb) ar

theorem bza_rise_same (w : rw_marked Q e o f M D P)
    (tt : SameRow Q t t₁) (aa : SameRow Q a a₁) (bb : SameRow Q b b₁)
    (ac : BZaRise Q e o t a b c) (ac' : BZaRise Q e o t₁ a₁ b₁ c₁) :
    SameRow Q c c₁ := by
  obtain ⟨_,tb,ar⟩ := ac
  obtain ⟨_,tb',ar'⟩ := ac'
  exact (an_group w).single ((ag_rows w aa (am_congr w tb tb' tt bb) am_refl).mp ar) ar'

/-- Moving the four coefficients together moves the reading by
    the same number of copies of the second cubic reading. -/
theorem bza_rise_eval (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t)
    (aa : BZaRise Q e o t a A a₁) (bb : BZaRise Q e o t b B b₁)
    (cc : BZaRise Q e o t c C' c₁) (dd : BZaRise Q e o t d D' d₁)
    (left : BZaEval Q e o a b c d i x) (right : BZaEval Q e o A B C' D' i y)
    (shift : BZaRise Q e o t x y z) : BZaEval Q e o a₁ b₁ c₁ d₁ i z := by
  obtain ⟨_,ta,ax⟩ := aa
  obtain ⟨_,tb,bx⟩ := bb
  obtain ⟨_,tc,cx⟩ := cc
  obtain ⟨_,td,dx⟩ := dd
  obtain ⟨_,ty,xy⟩ := shift
  obtain ⟨l,m,n,r,s,ai,lb,mi,nc,ri,sd⟩ := right
  have rt := cd_axis w ht
  obtain ⟨l',tl,_⟩ := am_total w rt l
  obtain ⟨m',tm,_⟩ := am_total w rt m
  obtain ⟨n',tn,_⟩ := am_total w rt n
  obtain ⟨r',tr,_⟩ := am_total w rt r
  obtain ⟨s',ts,_⟩ := am_total w rt s
  exact bza_eval_add w ax bx cx dx left
    ⟨l',m',n',r',s',am_compose w ta ai tl,ag_distrib w lb tl tb tm,
      am_compose w tm mi tn,ag_distrib w nc tn tc tr,
      am_compose w tr ri ts,ag_distrib w sd ts td ty⟩ xy

#print axioms BZaRise
#print axioms bza_rise
#print axioms bza_rise_whole
#print axioms bza_rise_same
#print axioms bza_rise_eval

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
