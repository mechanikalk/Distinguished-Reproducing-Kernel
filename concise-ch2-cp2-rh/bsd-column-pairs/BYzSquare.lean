import BYzSquareOff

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

/-- At zero square difference the grid adds the whole diagonal.
    At every other residue it counts precisely the p−1 nonzero gaps. -/
theorem byz_diff (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e u) (odd : ¬ CountDvd Q e o p u)
    (sq : am_mul Q e o p p m) (ht : rc_count Q e o t) (tp : Smaller Q e o t p)
    (tab : BCvTable Q e o p m C (BYzDiff Q e o p t))
    (read : CountRead Q e o C m a b) :
    (SameRow Q t o → ∃ s, IntrinsicSum Q a e s ∧ IntrinsicSum Q p p s) ∧
    (¬ SameRow Q t o → IntrinsicSum Q a e p) := by
  have test : ∀ i, BQSeen Q e o C m i → BYzSqDiag Q e o p i ∨ ¬ BYzSqDiag Q e o p i := by
    rintro i ⟨hi,ni,im,_⟩
    obtain ⟨y,z,_,_,_,_,cell,_⟩ := (bq_grid w hp.1 hp.2.1 sq).1 i hi ni im
    rcases hs_row_cases w y z with yes|no
    · exact .inl ⟨y,z,cell,yes⟩
    exact .inr (fun diag => no ((byz_sq_diag_iff w hp cell).mp diag))
  obtain ⟨j,_,k,_,left,right,jk⟩ := bqp_partition w test read
  have diag := byz_sq_diagonal w hp sq ht tp tab left
  have ke := byz_sq_off w hp two odd sq ht tab right
  obtain ⟨s,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have jp := az_rotate w jk ke ae
  refine ⟨fun eq => ⟨s,ae,(ag_rows w (diag.1 eq) am_refl am_refl).mp jp⟩,?_⟩
  intro ne
  have ps := (rc_add_zero w (diag.2 ne)).mp (an_swap w jp)
  exact (ag_rows w am_refl am_refl (am_rev ps)).mp ae

#print axioms byz_diff

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
