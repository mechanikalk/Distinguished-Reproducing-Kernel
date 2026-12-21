import BranchTwinRows

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Forgetting the two row names preserves and reflects all directions. -/
theorem branch_twin_axis (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let gate := fun i j => Q i j ∨ Links K i j
    ∀ x y, Contact.A gate x y ↔ Contact.A Q x y := by
  intro gate
  intro x y
  have p := (an_map w).1
  have rows : SameRow gate y x ↔ SameRow Q y x ∨ IntrinsicSum Q y x o :=
    branch_twin_rows w ee face y x
  constructor
  · rintro (same|no)
    · rcases rows.mp same with r|yx
      · exact .inl r
      exact frame_direction.mpr ((p.1.2.2 yx x).mpr
        (frame_direction.mp (.inl (fun _ => Iff.rfl))))
    refine .inr ?_
    rintro ⟨t,xt,yt⟩
    exact no ⟨t,.inl xt,.inl yt⟩
  intro h
  obtain ⟨v,yv⟩ := p.1.1 y
  rcases branch_row_cases w y x with same|diff
  · exact .inl (rows.mpr (.inl same))
  rcases branch_row_cases w v x with same|apart
  · exact .inl (rows.mpr (.inr ((ag_rows w am_refl same am_refl).mp yv)))
  have hv : Contact.A Q x v :=
    frame_direction.mpr ((p.1.2.2 yv x).mp (frame_direction.mp h))
  have noY : ¬ ∃ t, Q x t ∧ Q y t := Or.resolve_left h diff
  have noV : ¬ ∃ t, Q x t ∧ Q v t := Or.resolve_left hv apart
  refine .inr ?_
  rintro ⟨t,xt,yt⟩
  rcases xt with a|a
  · rcases yt with b|b
    · exact noY ⟨t,a,b⟩
    exact noV ⟨t,a,((face y v).mp yv t).mp b⟩
  obtain ⟨u,xu⟩ := p.1.1 x
  obtain ⟨r,tr⟩ := p.1.1 t
  have xr := (p.2.2 (an_swap w xu) tr).mp (((face x u).mp xu t).mp a)
  rcases yt with b|b
  · exact noV ⟨r,xr,(p.2.2 yv tr).mp b⟩
  exact noY ⟨r,xr,(p.2.2 (an_swap w yv) tr).mp (((face y v).mp yv t).mp b)⟩

#print axioms branch_twin_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
