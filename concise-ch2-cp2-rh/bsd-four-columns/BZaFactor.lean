import BZaProduct
import BZaExpand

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

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- Each extra index is summed before the four entries. -/
def BZaFactor (Q : X → X → Prop) (e o p : X)
    (F : X → X → X → X → X → X → Prop) (G : X → X → X → X → X → Prop) : Prop :=
  BZaAcross Q e o p F ∧ BZaRows Q e o p G ∧
    ∀ a b c d s t, Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d →
      BYzSum Q e o p (F a b c d) s → G a b c d t → SameRow Q s t

theorem bza_original (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) :
    BZaFactor Q e o p (BZaCell Q e o p) (BZaTrace Q e o p) :=
  ⟨bza_across w hp,bza_traces w hp,
    fun _ _ _ _ _ _ ha hb hc hd => byz_unique w (bza_cells w hp ha hb hc hd)⟩

theorem bza_hold (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) (data : BZaRows Q e o p H₄)
    (ha : Whole Q e o a) (hb : Whole Q e o b) (hc : Whole Q e o c) (hd : Whole Q e o d) :
    BYzData Q e o (fun _ => H₄ a b c d) :=
  ⟨fun _ _ => data.1 a b c d ha hb hc hd,fun _ _ _ => data.2.1 _ _ _ _ _ ha hb hc hd,
    fun _ _ _ _ _ _ => data.2.2 _ _ _ _ _ _ _ _ _ _ ha hb hc hd ha hb hc hd
      (bv_equal w hp am_refl) (bv_equal w hp am_refl) (bv_equal w hp am_refl) (bv_equal w hp am_refl)⟩

theorem bza_left (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (fixed : BZaRows Q e o p H₄) (law : BZaFactor Q e o p F₅ G₄) :
    BZaFactor Q e o p (fun a b c d i => BZaTimes Q e o H₄ (fun a b c d => F₅ a b c d i) a b c d)
      (BZaTimes Q e o H₄ G₄) := by
  have rows := fun a b c d ha hb hc hd => byz_product w
    (bza_hold (a:=a) (b:=b) (c:=c) (d:=d) w hp fixed ha hb hc hd) (law.1.2 _ _ _ _ ha hb hc hd)
  refine ⟨⟨fun _ hi => bza_times w fixed (law.1.1 _ hi),rows⟩,bza_times w fixed law.2.1,?_⟩
  rintro a b c d s t ha hb hc hd scan ⟨u,v,hu,hv,uv⟩
  have whole := fixed.2.1 _ _ _ _ _ ha hb hc hd hu
  have unique := (bza_hold w hp fixed ha hb hc hd).2.2 o o u
  obtain ⟨x,read⟩ := byz_exist w (law.1.2 _ _ _ _ ha hb hc hd) hp.1
  have us : am_mul Q e o u x s := by
    refine byz_scale w whole (rows _ _ _ _ ha hb hc hd) ?_ read scan
    rintro i j k hi fj ⟨l,m,hl,fm,lm⟩
    exact am_move w lm (am_rev (unique l (rc_null am_refl) am_refl hu hl))
      ((law.1.2 _ _ _ _ ha hb hc hd).2.2 i i m j hi am_refl fm fj) am_refl
  exact am_congr w us uv am_refl (law.2.2 _ _ _ _ _ _ ha hb hc hd read hv)

theorem bza_right (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (law : BZaFactor Q e o p F₅ G₄) (fixed : BZaRows Q e o p H₄) :
    BZaFactor Q e o p (fun a b c d i => BZaTimes Q e o (fun a b c d => F₅ a b c d i) H₄ a b c d)
      (BZaTimes Q e o G₄ H₄) := by
  have rows := fun a b c d ha hb hc hd => byz_product w
    (law.1.2 a b c d ha hb hc hd) (bza_hold w hp fixed ha hb hc hd)
  refine ⟨⟨fun _ hi => bza_times w (law.1.1 _ hi) fixed,rows⟩,bza_times w law.2.1 fixed,?_⟩
  rintro a b c d s t ha hb hc hd scan ⟨v,u,hv,hu,vu⟩
  have whole := fixed.2.1 _ _ _ _ _ ha hb hc hd hu
  have unique := (bza_hold w hp fixed ha hb hc hd).2.2 o o u
  obtain ⟨x,read⟩ := byz_exist w (law.1.2 _ _ _ _ ha hb hc hd) hp.1
  have us : am_mul Q e o u x s := by
    refine byz_scale w whole (rows _ _ _ _ ha hb hc hd) ?_ read scan
    rintro i j k hi fj ⟨m,l,fm,hl,ml⟩
    have jm := (law.1.2 _ _ _ _ ha hb hc hd).2.2 i i m j hi am_refl fm fj
    exact aq_comm w (am_move w ml jm (am_rev (unique l (rc_null am_refl) am_refl hu hl)) am_refl)
      (am_star_axis w (whole_real w whole))
  exact am_congr w us (aq_comm w vu (am_star_axis w (whole_real w whole))) am_refl
    (law.2.2 _ _ _ _ _ _ ha hb hc hd read hv)

#print axioms BZaFactor
#print axioms bza_original
#print axioms bza_hold
#print axioms bza_left
#print axioms bza_right
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
