import BYsDrop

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

/-- The old family enlarged by the tangent, and its one translate by r,
    are disjoint and exhaust the original span. Each proper step switches
    between the two. -/
def BYsCut (Q : X → X → Prop) (e o A B : X) (C : X → Prop) (r t : X) : Prop :=
  BUSpan Q e o A B C r t ∧ ¬ C t ∧ ¬ BUSpan Q e o A B C t r ∧
  (∀ x, BUSpan Q e o A B C r x ↔
    BUSpan Q e o A B C t x ∨ BYsNear Q e o A B (BUSpan Q e o A B C t) r x) ∧
  (∀ x, BYsNear Q e o A B (BUSpan Q e o A B C t) r x → ¬ BUSpan Q e o A B C t x) ∧
  BYsCross Q e o A B r (BUSpan Q e o A B C t)
    (BYsNear Q e o A B (BUSpan Q e o A B C t) r) ∧
  BYsCross Q e o A B r (BYsNear Q e o A B (BUSpan Q e o A B C t) r)
    (BUSpan Q e o A B C t)

theorem bys_split (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (free : BUFree Q e o A B C r)
    (tan : BCuChord Q e o A B r ρ r ρ t u a d)
    (form : BCuQuot Q e o A r r g) (pair : IntrinsicSum Q ρ ρ p)
    (law : am_mul Q e o a p g) : BYsCut Q e o A B C r t := by
  obtain ⟨rt,nt,no⟩ := bys_drop w hA hB mask nh closed free tan form pair law
  let E := BUSpan Q e o A B C t
  let I := BYsNear Q e o A B E r
  have live : BULive Q e o A B r := ⟨ρ,tan.1⟩
  have left : BUClosed Q e o A B E := bu_span w closed ⟨u,tan.2.2.1⟩
  have right := bys_slice w hA hB left live no
  have ir : I r := .inl am_refl
  have edge := (bcu_lines w tan).1
  have ne : ¬ SameRow Q r t := fun eq => no (left.2.1 t r bu_seed (am_rev eq))
  have forward : BYsCross Q e o A B r E I :=
    fun x z ex step => .inr ⟨x,ex,byr_rotate w step.1⟩
  have reverse : BYsCross Q e o A B r I E := by
    rintro x z near ⟨line,proper⟩
    rcases hs_row_cases w r x with rx|nx
    · have nz := fun (rz : SameRow Q r z) => proper ⟨rx,rz⟩
      exact left.2.1 t z bu_seed (byr_unique w hA hB mask nh tan.1 edge
        (byr_move w line am_refl (am_rev rx) am_refl) ne nz)
    rcases near with rx|⟨c,ec,hit⟩
    · exact (nx rx).elim
    exact byr_both w hA hB left no (.inr ⟨t,bu_seed,edge⟩) nx ec hit line
  refine ⟨rt,nt,no,?_,fun _ => bys_near_out w left no,forward,reverse⟩
  intro x
  constructor
  · have arm := bys_union (C := E) (H' := E) left right
    refine bys_action w hA hB (C := C) (H' := fun z => E z ∨ I z) arm.1 arm.2.1 (fun _ c => .inl (bu_old c)) (.inr ir) ?_ x
    rintro a y z (ca|ra) hy line
    · exact arm.2.2 a y z (bu_old ca) hy line
    rcases hs_row_cases w r z with rz|nz
    · exact .inr (.inl rz)
    have step : BYsStep Q e o A B r y z :=
      ⟨byr_move w line (am_rev ra) am_refl am_refl,fun eq => nz eq.2⟩
    exact hy.elim (fun ey => .inr (forward y z ey step))
      (fun iy => .inl (reverse y z iy step))
  have span := bu_span w closed live
  rintro (ex|rx|⟨c,ec,hit⟩)
  · exact bu_nested rt ex
  · exact span.2.1 r x bu_seed rx
  exact span.2.2 r c x bu_seed (bu_nested rt ec) (byr_rotate w hit)

#print axioms BYsCut
#print axioms bys_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
