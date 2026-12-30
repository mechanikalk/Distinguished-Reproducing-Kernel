import BZaMove
import BZaProduct
import BZaVia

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

/-- A sum over all coefficient labels is zero if each scan along
    one fixed direction has zero sum. All scans use that same grid. -/
theorem bza_cancel (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hB : Whole Q e o B) (hC : Whole Q e o C') (hD : Whole Q e o D')
    (data : BZaRows Q e o p F₄)
    (all : ∀ a b c d u, Whole Q e o a → Whole Q e o b → Whole Q e o c → Whole Q e o d →
      BYzSum Q e o p (BZaVia Q e o A B C' D' F₄ a b c d) u → SameRow Q u o)
    (read : BZaSum Q e o p F₄ s) : SameRow Q s o := by
  have law := bza_via w hp hA hB hC hD data
  have fresh := bza_run w hp law
  obtain ⟨v,total⟩ := bza_exists w hp fresh
  have vo : SameRow Q v o := by
    refine bk_zero w ?_ total
    rintro _ _ ha na ⟨a,ai,r⟩
    refine bk_zero w ?_ r
    rintro _ _ hb nb ⟨b,bi,t⟩
    refine bk_zero w ?_ t
    rintro _ _ hc nc ⟨c,ci,f⟩
    refine bk_zero w ?_ f
    rintro _ _ hd nd ⟨d,di,g⟩
    exact all a b c d _ (.inl (byz_before w ha na ai)) (.inl (byz_before w hb nb bi))
      (.inl (byz_before w hc nc ci)) (.inl (byz_before w hd nd di)) g
  obtain ⟨r,out⟩ := byz_exist w (bza_out w hp law) hp.1
  have rv := bza_exchange w hp law fresh
    (fun _ _ _ _ _ _ ha hb hc hd => byz_unique w (law.2 _ _ _ _ ha hb hc hd)) out total
  have hs := bza_whole w hp data read
  obtain ⟨j,scan⟩ := byz_exist w (byz_const w hs) hp.1
  have rj : SameRow Q r j := by
    refine byz_match w (byz_const w hs) ?_ out scan
    intro t u z ht moved zs
    refine am_trans (bza_move w hp ht hA hB hC hD (law.1 t ht) data ?_ moved read) (am_rev zs)
    rintro a b c d a₁ b₁ c₁ d₁ x y ha hb hc hd aa bb cc dd
      ⟨a₂,b₂,c₂,d₂,aa',bb',cc',dd',at₂⟩ at₁
    exact data.2.2 _ _ _ _ _ _ _ _ _ _
      (bza_rise_whole w ht ha hA aa') (bza_rise_whole w ht hb hB bb')
      (bza_rise_whole w ht hc hC cc') (bza_rise_whole w ht hd hD dd')
      (bza_rise_whole w ht ha hA aa) (bza_rise_whole w ht hb hB bb)
      (bza_rise_whole w ht hc hC cc) (bza_rise_whole w ht hd hD dd)
      (bv_equal w hp (bza_rise_same w am_refl am_refl am_refl aa aa'))
      (bv_equal w hp (bza_rise_same w am_refl am_refl am_refl bb bb'))
      (bv_equal w hp (bza_rise_same w am_refl am_refl am_refl cc cc'))
      (bv_equal w hp (bza_rise_same w am_refl am_refl am_refl dd dd')) at₂ at₁
  exact ((am_zero w (byz_constant w hs hp.1 scan)).mp
    (am_trans (am_rev rj) (am_trans rv vo))).resolve_right hp.2.1

#print axioms bza_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
