import BYlPay
import BYlOuter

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

/-- With four times the prime count below r and four times the early
    error per prime below n, k becomes (k+1)/4 on the omitted part. -/
theorem byl_bound (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (hc : rc_count Q e o c) (hk : rc_count Q e o k)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (test : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Smaller Q e o i n →
      BOTotal Q e o F i u → BEBox Q e o m k i u ∨ ∀ y, am_mul Q e o m u y → Box Q e o y c)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (tally : BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n l)
    (hf : rc_count Q e o a)
    (fl : am_mul Q e o a l d) (dr : Within Q e o d r)
    (fc : am_mul Q e o a c i) (il : am_mul Q e o i l t) (tn : Within Q e o t n)
    (fm : am_mul Q e o a m j) (ks : IntrinsicSum Q k e b)
    (abs : BOScan Q e o (BSmSize Q e o (BLAt Q e o F
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n v) :
    BEBox Q e o j b n v := by
  have hl : rc_count Q e o l := by
    refine bsz_div_scan w ?_ tally
    rintro _ _ _ _ (⟨_,eq⟩|⟨_,eq⟩)
    · exact count_move w (count_one w) (am_rev eq)
    exact rc_null eq
  have hv := bsz_div_scan w (fun _ _ _ _ term => term.1) abs
  obtain ⟨q,hq,sq⟩ := cd_mul w hn hn
  obtain ⟨u,hu,ku⟩ := cd_mul w hk hq
  obtain ⟨s,hs,cn⟩ := cd_mul w hc hn
  obtain ⟨z,hz,rs⟩ := cd_mul w hr hs
  obtain ⟨h,uz⟩ := (an_group w).reversible.toProbeSum.total u z
  obtain ⟨y,_,hly⟩ := cd_mul w (count_add w hu hz uz) hl
  obtain ⟨α,_,rm⟩ := cd_mul w hr hm
  obtain ⟨x,rv,box⟩ := byl_outer w data hm hc hk hn nn test hr rm sq ku cn rs uz tally hly abs
  obtain ⟨β,hβ,mv⟩ := cd_mul w hm hv
  obtain ⟨γ,_,jv⟩ := cd_mul w (count_mul w hf hm fm) hv
  obtain ⟨g,_,bg⟩ := cd_mul w (rc_succ hk ks) hq
  exact ⟨γ,q,g,jv,sq,bg,byl_pay w hr nr hf hl hc hn hu hβ fl dr fc il tn cn rs uz hly
    (bhc_assoc w rm mv rv) box (bhc_assoc w fm mv jv) sq
    (ad_right w (an_group w) ks ku am_one_left bg)⟩

#print axioms byl_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
