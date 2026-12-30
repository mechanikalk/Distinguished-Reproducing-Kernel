import BZaThree
import BZaPay
import BZaReduce
import BZaUpper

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

/-- At every retained prime the original coefficient satisfies
    a⁴ ≤ 48 p³. The two sides use the same prime and the same grid. -/
theorem bza_quartic (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (keep : ¬ CountDvd Q e o p h)
    (ab : BUCoeff Q e o A B h p a) (aa : am_mul Q e o a a b) (bb : am_mul Q e o b b v)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e g)
    (four : IntrinsicSum Q u u k)
    (twelve : am_mul Q e o k g q) (forty : am_mul Q e o k q z)
    (pp : am_mul Q e o p p i) (pi : am_mul Q e o p i c) (mp : am_mul Q e o z c m) :
    Within Q e o v m := by
  rcases bcv_decide w hp hA with null|live
  · exact bza_axis_four w hp hA hB mask keep null ab aa bb two three four twelve forty pp pi mp
  have ng := (bza_three w hA hB mask hp keep two three).1
  have hu := rc_succ (count_one w) two
  have hk := count_add w hu hu four
  have ha := (bu_reading w hA hB mask).1.2.1 p a hp.1 hp.2.1 ab
  have hv := count_mul w (whole_square w ha aa) (whole_square w ha aa) bb
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  obtain ⟨a₁,initial⟩ := (bza_traces w hp).1 e o A B (.inl (count_one w)) ho hA hB
  have same := bza_trace w hp hA hB (byz_prime w hp hA hB mask keep ab) initial
  obtain ⟨t,ht,te⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨l,hl,tv⟩ := cd_mul w ht hv
  obtain ⟨j,hj,pl⟩ := cd_mul w hp.1 hl
  obtain ⟨d,_,tj⟩ := cd_mul w ht hj
  obtain ⟨s,read⟩ := bza_exists w hp (bza_power w hp)
  obtain ⟨f₁,fs,_⟩ := am_total w (cd_axis w hk) s
  obtain ⟨hs,bound⟩ := bza_cost w hp hA hB live two three four ng initial
    (am_move w aa same same am_refl) bb hv ht te tv pl tj read fs
  have hc := count_mul w hp.1 (count_mul w hp.1 hp.1 pp) pi
  obtain ⟨r,hr,pc⟩ := cd_mul w hp.1 hc
  obtain ⟨x,hx,pr⟩ := cd_mul w hp.1 hr
  obtain ⟨y,hy,xy⟩ := cd_mul w hp.1 hx
  obtain ⟨n,_,vs⟩ := cd_mul w (rc_succ hu three) hy
  exact bza_reduce w hp ht te two three four twelve forty hv hl hs tv pl tj fs bound
    pp pi pc pr xy vs (bza_upper w hp two three pp pi pc pr xy vs read) mp

#print axioms bza_quartic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
