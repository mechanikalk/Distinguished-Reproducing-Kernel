import BYbReturn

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

/-- The finite estimate in bwy_lift uses exactly one earlier level.
    Request just that level and propagate the original violation if present. -/
theorem byc_lift (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (dst : BOData Q e o G) (hi : rc_count Q e o i)
    (pass : ∀ n m l x y a b c z, rc_count Q e o n → ¬ SameRow Q n o →
      am_mul Q e o n n m → rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o m l →
      BOScan Q e o (BACharge Q e o F l) o n x → BOScan Q e o (BACharge Q e o G l) o m y →
      IntrinsicSum Q y y a → IntrinsicSum Q a y b → am_mul Q e o i l c →
      IntrinsicSum Q b c z → Within Q e o x z)
    {R₀ : Prop} (mass : ∀ j, rc_count Q e o j → BXyLevel Q e o F j ∨ R₀) :
    ∀ k, rc_count Q e o k → BXyLevel Q e o G k ∨ R₀ := by
  intro k hk
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨s,two⟩ := plus e e
  obtain ⟨t,three⟩ := plus s e
  have hs := rc_succ (count_one w) two
  have ht := rc_succ hs three
  obtain ⟨r,hr,tk⟩ := cd_mul w ht hk
  obtain ⟨j,ri⟩ := plus r i
  have hj := count_add w hr hi ri
  rcases mass j hj with ⟨d,hd,late⟩|done
  case inr => exact .inr done
  obtain ⟨n,dn⟩ := plus d e
  have hn := rc_succ hd dn
  have nn := roc_live w hd dn
  obtain ⟨m,hm,sq⟩ := cd_mul w hn hn
  have nm := count_square_bound w hn sq
  have high := (late n hn ⟨e,count_one w,dn⟩).2
  refine .inl ⟨m,hm,?_⟩
  intro N hN mN
  refine ⟨count_common_multiple w hN,?_⟩
  intro l hl nl cover
  have upto : BACovers Q e o m l :=
    fun a ha na am => cover a ha na (within_trans w am mN)
  have early : BACovers Q e o n l :=
    fun a ha na an => upto a ha na (within_trans w an nm)
  refine ⟨ba_supply w dst hN hl cover,?_⟩
  intro u v kl full
  obtain ⟨x,first⟩ := ba_supply w src hn hl early
  obtain ⟨y,last,yv⟩ := bsp_tail_prefix w dst hm mN full
  have hy := ba_count w last
  obtain ⟨a,_,sy⟩ := cd_mul w hs hy
  obtain ⟨b,_,ty⟩ := cd_mul w ht hy
  obtain ⟨c,_,il⟩ := cd_mul w hi hl
  obtain ⟨z,bc⟩ := plus b c
  have xz := pass n m l x y a b c z hn nn sq hl nl upto first last
    ((ri_double w two).mp sy) (ad_right w grp three sy am_one_left ty) il bc
  obtain ⟨p,_,rl⟩ := cd_mul w hr hl
  obtain ⟨q,_,jl⟩ := cd_mul w hj hl
  have qx := (high l hl nl early).2 q x jl first
  have pb := be_skip w (ad_right w grp ri rl il jl) bc (within_trans w qx xz)
  exact within_trans w (be_order w ht (roc_live w hs three) (count_mul w hk hl kl) hy
    (bhc_assoc w tk kl rl) ty pb) yv

theorem byc_keep (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (dst : BOData Q e o G)
    (keep : ∀ d y, F d y → Smaller Q e o y o → G d y)
    (mass : BXyLevel Q e o F k) : BXyLevel Q e o G k := by
  obtain ⟨b,hb,late⟩ := mass
  refine ⟨b,hb,?_⟩
  intro n hn bn
  obtain ⟨avail,lower⟩ := late n hn bn
  refine ⟨avail,?_⟩
  intro l hl nl cover
  obtain ⟨⟨x,part⟩,bound⟩ := lower l hl nl cover
  refine ⟨ba_supply w dst hn hl cover,?_⟩
  intro z y kl full
  exact within_trans w (bound z x kl part)
    (bwy_support_prefix w src dst keep hn hl nl cover part full)

#print axioms byc_lift
#print axioms byc_keep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
