import BZaRows
import BZaSlope
import BZaPerm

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {C' D' : X}
variable {F₄ G₄ : X → X → X → X → X → Prop}

/-- Translate the last coefficient and sum it away. The three
    remaining coefficients keep their own original displacements. -/
theorem bza_move_step (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ht : rc_count Q e o t)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hC : Whole Q e o C') (hD : Whole Q e o D')
    (dataF : BZaRows Q e o p F₄) (dataG : BZaRows Q e o p G₄)
    (shift : ∀ a b c d a₁ b₁ c₁ d₁ s u,
      Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d →
      BZaRise Q e o t a A a₁ → BZaRise Q e o t b B b₁ →
      BZaRise Q e o t c C' c₁ → BZaRise Q e o t d D' d₁ →
      F₄ a b c d s → G₄ a₁ b₁ c₁ d₁ u → SameRow Q s u) :
    ∀ a b c d a₁ b₁ c₁ d₁ s u,
      Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d →
      BZaRise Q e o t a o a₁ → BZaRise Q e o t b A b₁ →
      BZaRise Q e o t c B c₁ → BZaRise Q e o t d C' d₁ →
      BZaFold Q e o p F₄ a b c d s → BZaFold Q e o p G₄ a₁ b₁ c₁ d₁ u → SameRow Q s u := by
  intro a b c d a₁ b₁ c₁ d₁ s u _ hb hc hd _ bb cc dd left right
  have hb' := bza_rise_whole w ht hb hA bb
  have hc' := bza_rise_whole w ht hc hB cc
  have hd' := bza_rise_whole w ht hd hC dd
  obtain ⟨i,ti,_⟩ := am_total w (cd_axis w ht) D'
  have hi := whole_mul w (.inl ht) hD ti
  have he : Whole Q e o e := .inl (count_one w)
  have ne : ¬ BVNull Q e o p e := by
    intro hit
    have pe := bp_even_count w hp (count_one w) ((bcv_null w hp he).mp hit)
    exact bsp_avoid_unit w e p hp pe pe
  refine bza_perm w hp hi he ne (bza_last w hp dataF hb hc hd)
    (bza_last w hp dataG hb' hc' hd') ?_ left right
  intro x y j k r z hx _ hy _ ex ir zy fx gy
  have rx := am_congr w ex am_one_left am_refl am_refl
  have xi := an_swap w ((ag_rows w am_refl rx am_refl).mp ir)
  have hz := whole_add w (.inl hx) hi xi
  obtain ⟨l,gz⟩ := dataG.1 b₁ c₁ d₁ z hb' hc' hd' hz
  exact am_trans (shift b c d x b₁ c₁ d₁ z j l hb hc hd (.inl hx) bb cc dd ⟨i,ti,xi⟩ fx gz)
    (dataG.2.2 _ _ _ _ _ _ _ _ _ _ hb' hc' hd' hz hb' hc' hd' (.inl hy)
      (bv_equal w hp am_refl) (bv_equal w hp am_refl) (bv_equal w hp am_refl) zy gz gy)

/-- The four displacements use one and the same multiplier t.
    Replacing all four coefficient labels preserves the signed sum. -/
theorem bza_move (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ht : rc_count Q e o t)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hC : Whole Q e o C') (hD : Whole Q e o D')
    (dataF : BZaRows Q e o p F₄) (dataG : BZaRows Q e o p G₄)
    (shift : ∀ a b c d a₁ b₁ c₁ d₁ s u,
      Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d →
      BZaRise Q e o t a A a₁ → BZaRise Q e o t b B b₁ →
      BZaRise Q e o t c C' c₁ → BZaRise Q e o t d D' d₁ →
      F₄ a b c d s → G₄ a₁ b₁ c₁ d₁ u → SameRow Q s u)
    (left : BZaSum Q e o p F₄ s) (right : BZaSum Q e o p G₄ u) : SameRow Q s u := by
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  have oo : BZaRise Q e o t o o o :=
    ⟨o,am_zero_right w (cd_axis w ht),((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1⟩
  have one := bza_move_step w hp ht hA hB hC hD dataF dataG shift
  have f₁ := bza_fold w hp dataF
  have g₁ := bza_fold w hp dataG
  have two := bza_move_step w hp ht ho hA hB hC f₁ g₁ one
  have f₂ := bza_fold w hp f₁
  have g₂ := bza_fold w hp g₁
  have three := bza_move_step w hp ht ho ho hA hB f₂ g₂ two
  have four := bza_move_step w hp ht ho ho ho hA (bza_fold w hp f₂) (bza_fold w hp g₂) three
  exact four o o o o o o o o s u ho ho ho ho oo oo oo oo left right

#print axioms bza_move_step
#print axioms bza_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
