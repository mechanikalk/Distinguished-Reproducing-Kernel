import BYzModel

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

/-- The same translated fourth power is used for every scale t. -/
def BZaFourth (Q : X → X → Prop) (e o p d a t u : X) : Prop :=
  ∃ s q r j, am_mul Q e o t t s ∧ am_mul Q e o s s q ∧ am_mul Q e o a q r ∧
    IntrinsicSum Q d r j ∧ BVAt Q e o p j u

theorem bza_fourth (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hd : Whole Q e o d) (ha : Whole Q e o a) :
    BCvRange Q e o p (BZaFourth Q e o p d a) := by
  have grp := an_group w
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨s,hs,tt⟩ := cd_mul w ht ht
    obtain ⟨q,hq,ss⟩ := cd_mul w hs hs
    obtain ⟨r,aq,_⟩ := am_total w (am_star_axis w (whole_real w ha)) q
    obtain ⟨j,dr⟩ := grp.reversible.toProbeSum.total d r
    have hj := whole_add w hd (whole_mul w ha (.inl hq) aq) dr
    obtain ⟨u,hu,up,ju⟩ := bv_reduce w hp (count_one w)
      (fun hit => bsp_avoid_unit w e p hp hit hit) hj am_one_left
    exact ⟨u,hu,up,s,q,r,j,tt,ss,aq,dr,ju⟩
  · rintro t x y hx hy xp yp ⟨_,_,_,_,tt,ss,aq,dr,jx⟩ ⟨_,_,_,_,tt',ss',aq',dr',jy⟩
    have h := am_congr w tt tt' am_refl am_refl
    have rr := am_congr w aq aq' am_refl (am_congr w ss ss' h h)
    have jj := grp.single ((ag_rows w am_refl rr am_refl).mp dr) dr'
    exact bv_unique w hp hx hy xp yp (bv_at_move w jx jj am_refl) jy
  rintro t v x y ⟨s,q,r,j,tt,ss,aq,dr,jx⟩ tv xy
  exact ⟨s,q,r,j,am_move w tt tv tv am_refl,ss,aq,dr,bv_at_move w jx am_refl xy⟩

/-- Test a square at the corresponding positive scan index. -/
def BZaFourthRow (Q : X → X → Prop) (e o p t i : X) : Prop :=
  ∃ y, IntrinsicSum Q y e i ∧ BCvRoot Q e o p y t

theorem bza_four_decide (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ht : Whole Q e o t) (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) :
    BZaFourthRow Q e o p t i ∨ ¬ BZaFourthRow Q e o p t i := by
  have grp := an_group w
  obtain ⟨x,hx,xi⟩ := (rc_cases hi).resolve_left ni
  obtain ⟨r,hr,xx⟩ := cd_mul w hx hx
  obtain ⟨g,tg⟩ := grp.reversible.onto t r
  have hg := bpo_diff w (.inl hr) ht (an_swap w tg)
  rcases bcv_decide w hp hg with yes|no
  · exact .inl ⟨x,xi,r,xx,g,tg,yes⟩
  refine .inr ?_
  rintro ⟨y,yi,s,yy,st⟩
  have yx := rc_injective w yi xi am_refl
  have rt := bv_at_move w st (am_congr w yy xx yx yx) am_refl
  exact no (bv_blank w (bv_diff w hp (bv_equal w hp am_refl) rt tg
    (grp.reversible.toProbeSum.zero (ra_origin w) t).2))

#print axioms BZaFourth
#print axioms bza_fourth
#print axioms BZaFourthRow
#print axioms bza_four_decide

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
