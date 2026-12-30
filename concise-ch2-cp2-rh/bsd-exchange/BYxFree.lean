import BYxIntersect
import BYxOrbit
import BYxCoordinate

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

/-- Pull the original strict test back to the seed alone. The true
    tangent still lies in the smaller span. -/
theorem byx_single (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (live : BULive Q e o A B r)
    (free : BUFree Q e o A B C r) :
    BUFree Q e o A B (fun _ => False) r ∧
      ∀ x, BUSpan Q e o A B (fun _ => False) r x → ¬ C x := by
  have apart : ∀ x, BUSpan Q e o A B (fun _ => False) r x → ¬ C x :=
    fun _ hit => byx_disjoint w hA hB mask nh closed live free hit
  refine ⟨⟨fun h => h,?_⟩,apart⟩
  intro x rx _
  have drop := ((bys_core w A B h hA hB mask nh C r closed live).1.mp free).2
  obtain ⟨t,line,_,miss⟩ := drop x (byx_incl (fun _ h => h.elim) rx) (apart x rx)
  have lx := (bu_span w byx_null live).1 x rx
  have span := bu_span w byx_null lx
  exact ⟨t,span.2.2 x x t bu_seed bu_seed line,fun h => h,
    fun tx => miss (byx_incl (fun _ h => h.elim) tx)⟩

/-- Lift a strict drop of the representative to a strict drop of the
    actual new position. A possible return would restrict to a return
    within the original one-seed span. -/
theorem byx_lift (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (live : BULive Q e o A B r)
    (single : BUFree Q e o A B (fun _ => False) r)
    (apart : ∀ x, BUSpan Q e o A B (fun _ => False) r x → ¬ C x) :
    BUFree Q e o A B C r := by
  refine ⟨apart r bu_seed,?_⟩
  intro y ry ny
  obtain ⟨x,rx,near,_⟩ := byx_coordinate w hA hB closed live apart ry ny
  obtain ⟨z,xz,_,miss⟩ := single.2 x rx (fun h => h)
  have small := bu_span w byx_null live
  have rz := bu_nested rx xz
  have ly := (bu_span w closed live).1 y ry
  have yx := byx_near w closed ly bu_seed (bys_near_rev w near)
  refine ⟨z,bu_nested yx (byx_incl (fun _ h => h.elim) xz),apart z rz,?_⟩
  intro zy
  have zx := bu_nested zy yx
  have both : ∀ a, False ↔ C a ∧ BUSpan Q e o A B (fun _ => False) r a :=
    fun a => ⟨fun h => h.elim,fun h => apart a h.2 h.1⟩
  exact miss ((byx_intersect w hA hB closed small byx_null both rz).mpr ⟨zx,rx⟩)

/-- The full test over C has exactly two independent obligations.
    Only the intersection test refers to C. -/
theorem byx_free (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (live : BULive Q e o A B r) :
    BUFree Q e o A B C r ↔ BUFree Q e o A B (fun _ => False) r ∧
      ∀ x, BUSpan Q e o A B (fun _ => False) r x → ¬ C x :=
  ⟨byx_single w hA hB mask nh closed live,
    fun pair => byx_lift w hA hB closed live pair.1 pair.2⟩

#print axioms byx_single
#print axioms byx_lift
#print axioms byx_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
