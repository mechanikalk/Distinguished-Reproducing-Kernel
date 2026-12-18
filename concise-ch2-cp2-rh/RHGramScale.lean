import RHGramCross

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

variable {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Row factors i,j and column factors k,l can be independent. -/
theorem cross_diagonal (w : rw_marked Q e o f M D P)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o) (nk : ¬ SameRow Q k o) (nl : ¬ SameRow Q l o)
    (rk : Aligned Q e k) (rl : Aligned Q e l)
    (ik : am_mul Q e o i k i') (jl : am_mul Q e o j l j')
    (il : am_mul Q e o i l k') (jk : am_mul Q e o j k l')
    (ia : am_mul Q e o i' a a') (jb : am_mul Q e o j' b b')
    (kc : am_mul Q e o k' c c') (ld : am_mul Q e o l' d d')
    (ra : Aligned Q e a) (rc : Aligned Q e c) :
    CrossFraction Q e o a b c d r ↔ CrossFraction Q e o a' b' c' d' r := by
  obtain ⟨u,ij,_⟩ := am_total w (ad_axis w ik) j
  obtain ⟨v,kl,_⟩ := am_total w rk l
  obtain ⟨m,uv,_⟩ := am_total w (am_closed w ij (ad_axis w jl)) v
  have live := aq_live w uv (aq_live w ij ni nj) (aq_live w kl nk nl)
  exact fraction_scale w (aq_quad w ij kl ik jl uv)
    (aq_quad w ij (aq_comm w kl rl) il jk uv) live ia jb kc ld ra rc

theorem gram_factor (w : rw_marked Q e o f M D P)
    (h : hs_form Q e o sign A₁ A₃ a) (one : hs_smul Q e o i A₁ B₁)
    (three : hs_smul Q e o j A₃ B₃) (jk : am_star Q e o j k) (ik : am_mul Q e o i k l) :
    ∃ u, am_mul Q e o l a u ∧ hs_form Q e o sign B₁ B₃ u := by
  obtain ⟨v,ka,_⟩ := am_total w (am_star_axis w (am_star_rev w jk)) a
  obtain ⟨u,iv,_⟩ := am_total w (ad_axis w ik) v
  exact ⟨u,am_compose w ik ka iv,hs_first w (hs_second w h jk three.1 three.2 ka) one.1 one.2 iv⟩

theorem gram_scale (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e A₁.1) (rb : Aligned Q e A₂.1)
    (rc : Aligned Q e A₃.1) (rd : Aligned Q e A₄.1)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o) (nk : ¬ SameRow Q k o) (nl : ¬ SameRow Q l o)
    (one : hs_smul Q e o i A₁ B₁) (two : hs_smul Q e o j A₂ B₂)
    (three : hs_smul Q e o k A₃ B₃) (four : hs_smul Q e o l A₄ B₄) :
    GramCross Q e o sign A₁ A₂ A₃ A₄ r ↔ GramCross Q e o sign B₁ B₂ B₃ B₄ r := by
  obtain ⟨a,ac⟩ := hs_total w sign ra rc A₁.2 A₃.2
  obtain ⟨b,bd⟩ := hs_total w sign rb rd A₂.2 A₄.2
  obtain ⟨c,ad⟩ := hs_total w sign ra rd A₁.2 A₄.2
  obtain ⟨d,bc⟩ := hs_total w sign rb rc A₂.2 A₃.2
  obtain ⟨p,rp,kp,_⟩ := am_star_total w (ad_axis w three.1)
  obtain ⟨q,rq,lq,_⟩ := am_star_total w (ad_axis w four.1)
  obtain ⟨_,ip,_⟩ := am_total w (ad_axis w one.1) p
  obtain ⟨_,jq,_⟩ := am_total w (ad_axis w two.1) q
  obtain ⟨_,iq,_⟩ := am_total w (ad_axis w one.1) q
  obtain ⟨_,jp,_⟩ := am_total w (ad_axis w two.1) p
  obtain ⟨_,ia,ac'⟩ := gram_factor w ac one three kp ip
  obtain ⟨_,jb,bd'⟩ := gram_factor w bd two four lq jq
  obtain ⟨_,kc,ad'⟩ := gram_factor w ad one four lq iq
  obtain ⟨_,ld,bc'⟩ := gram_factor w bc two three kp jp
  refine (gram_at w ac bd ad bc).trans (Iff.trans ?_ (gram_at w ac' bd' ad' bc').symm)
  exact cross_diagonal w ni nj (fun h => nk ((aq_star_zero w kp).mp h))
    (fun h => nl ((aq_star_zero w lq).mp h)) rp rq ip jq iq jp ia jb kc ld (hs_axis w ac) (hs_axis w ad)

#print axioms cross_diagonal
#print axioms gram_factor
#print axioms gram_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
