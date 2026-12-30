import BYxFree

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

/-- A prescribed direction survives enlargement of the base exactly
    when its relative span acquires no additional old point. -/
theorem byx_restrict (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (larger : BUClosed Q e o A B H')
    (sub : ∀ t, C t → H' t) (live : BULive Q e o A B r) :
    BUFree Q e o A B H' r ↔ BUFree Q e o A B C r ∧
      ∀ t, BUSpan Q e o A B C r t → H' t → C t := by
  have small := byx_free w hA hB mask nh closed live
  have big := byx_free w hA hB mask nh larger live
  constructor
  · intro free
    obtain ⟨one,apart⟩ := big.mp free
    refine ⟨small.mpr ⟨one,fun t rt ct => apart t rt (sub t ct)⟩,?_⟩
    intro t rt ht
    rcases byx_translate w hA hB closed live rt with ct|⟨y,ry,near⟩
    · exact ct
    apply (apart y ry _).elim
    rcases near with yt|⟨c,cc,line⟩
    · exact larger.2.1 t y ht (am_rev yt)
    exact larger.2.2 t c y ht (sub c cc) (byr_rotate w (byr_swap w line))
  rintro ⟨free,meet⟩
  obtain ⟨one,apart⟩ := small.mp free
  exact big.mpr ⟨one,fun t rt ht =>
    apart t rt (meet t (byx_incl (fun _ h => h.elim) rt) ht)⟩

/-- Both insertions can be tested over the very same base.
    Their entire relative spans must intersect exactly there. -/
theorem byx_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C)
    (lx : BULive Q e o A B x) (lr : BULive Q e o A B r) :
    (BUFree Q e o A B C x ∧ BUFree Q e o A B (BUSpan Q e o A B C x) r) ↔
      BUFree Q e o A B C x ∧ BUFree Q e o A B C r ∧
      ∀ t, C t ↔ BUSpan Q e o A B C x t ∧ BUSpan Q e o A B C r t := by
  have test := byx_restrict w hA hB mask nh closed (bu_span w closed lx)
    (fun _ h => bu_old h) lr
  constructor
  · rintro ⟨fx,fr⟩
    obtain ⟨solo,meet⟩ := test.mp fr
    exact ⟨fx,solo,fun t => ⟨fun h => ⟨bu_old h,bu_old h⟩,
      fun got => meet t got.2 got.1⟩⟩
  rintro ⟨fx,fr,meet⟩
  exact ⟨fx,test.mpr ⟨fr,fun t rt xt => (meet t).mpr ⟨xt,rt⟩⟩⟩

theorem byx_exchange (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C)
    (lx : BULive Q e o A B x) (lr : BULive Q e o A B r)
    (fx : BUFree Q e o A B C x) (fr : BUFree Q e o A B (BUSpan Q e o A B C x) r) :
    BUFree Q e o A B C r ∧ BUFree Q e o A B (BUSpan Q e o A B C r) x := by
  obtain ⟨first,second,meet⟩ := (byx_pair w hA hB mask nh closed lx lr).mp ⟨fx,fr⟩
  exact (byx_pair w hA hB mask nh closed lr lx).mpr
    ⟨second,first,fun t => ⟨fun ct => ⟨bu_old ct,bu_old ct⟩,
      fun got => (meet t).mpr ⟨got.2,got.1⟩⟩⟩

theorem byx_commute :
    BUSpan Q e o A B (BUSpan Q e o A B C x) r y ↔
      BUSpan Q e o A B (BUSpan Q e o A B C r) x y := by
  constructor
  · intro hit H closed incl hx
    exact hit H closed (fun t xt => xt H closed (fun a ca => incl a (bu_old ca)) hx)
      (incl r bu_seed)
  intro hit H closed incl hr
  exact hit H closed (fun t rt => rt H closed (fun a ca => incl a (bu_old ca)) hr)
    (incl x bu_seed)

#print axioms byx_restrict
#print axioms byx_pair
#print axioms byx_exchange
#print axioms byx_commute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
