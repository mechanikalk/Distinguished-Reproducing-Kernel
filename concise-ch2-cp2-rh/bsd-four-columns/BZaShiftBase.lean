import BZaCell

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

theorem bza_shift_add (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b c) (ai : am_mul Q e o a i x)
    (bi : am_mul Q e o b i y) (xy : IntrinsicSum Q x y z) :
    am_mul Q e o c i z := by
  have grp := an_group w
  obtain ⟨_,ci,_⟩ := am_total w (an_sum_axis w (ad_axis w ai) (ad_axis w bi) ab) i
  exact am_move w ci am_refl am_refl (grp.single (ad_right w grp ab ai bi ci) xy)

/-- Adding all four entries adds their readings at every abscissa. -/
theorem bza_eval_add (w : rw_marked Q e o f M D P)
    (aa : IntrinsicSum Q a a₁ a₂) (bb : IntrinsicSum Q b b₁ b₂)
    (cc : IntrinsicSum Q c c₁ c₂) (dd : IntrinsicSum Q d d₁ d₂)
    (xi : BZaEval Q e o a b c d i x) (yi : BZaEval Q e o a₁ b₁ c₁ d₁ i y)
    (xy : IntrinsicSum Q x y z) : BZaEval Q e o a₂ b₂ c₂ d₂ i z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,m,n,r,s,ai,lb,mi,nc,ri,sd⟩ := xi
  obtain ⟨j,k,p,q,t,ai',jb,ki,pc,qi,td⟩ := yi
  obtain ⟨l',lj⟩ := plus l j
  obtain ⟨m',mk⟩ := plus m k
  obtain ⟨n',np⟩ := plus n p
  obtain ⟨r',rq⟩ := plus r q
  obtain ⟨s',st⟩ := plus s t
  exact ⟨l',m',n',r',s',bza_shift_add w aa ai ai' lj,bp_grid w lb jb mk lj bb,
    bza_shift_add w mk mi ki np,bp_grid w nc pc rq np cc,
    bza_shift_add w rq ri qi st,bp_grid w sd td xy st dd⟩

#print axioms bza_shift_add
#print axioms bza_eval_add

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
