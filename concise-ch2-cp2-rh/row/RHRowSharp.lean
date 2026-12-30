import RHRowCompletion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- The analogous row-column-row test. Transpose the endpoints to
    test the other starting direction. Repeated cells are allowed. -/
def RowThree (W : X → X → X → Prop) (x y u v : X) :=
  ∃ p, W x y p ∧ W p x u ∧ W u p v

theorem row_block (face : hs_face K) (cells : ∀ x y t, U x y t ↔ ∃ z, K x y z ∧ K x t z)
    (xy : K x y z) (off : ∀ p, K x p z → K u p z → False) (v : X) :
    ¬ RowThree U x y u v := by
  rintro ⟨p,a,b,_⟩
  have xp := row_transfer face xy ((cells _ _ _).mp a)
  exact off p xp (row_transfer face xp (row_transpose face ((cells _ _ _).mp b)))

/-- Each face has opposite zero cells whose rows cannot share a zero.
    Both orientations of a three-step path fail on the very same pair. -/
theorem row_sharp (s : rax_solution Q e K L)
    (first : ∀ x y t, U x y t ↔ ∃ z, K x y z ∧ K x t z)
    (second : ∀ x y t, V x y t ↔ ∃ z, L x y z ∧ L x t z) :
    ∃ n, (RowCompletion U e n n e ∧ ¬ RowThree U e n n e ∧ ¬ RowThree U n e e n) ∧
         (RowCompletion V e e n n ∧ ¬ RowThree V e e n n) := by
  have t := (hs_both_inputs s).2
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp t)
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have zero := ra_origin w
  obtain ⟨kz,lz⟩ := hs_links_cells w k l
  have pole {x y : X} (xy : IntrinsicSum (Links L) x y o) (p : X) :
      K x p o ↔ L y p o := by
    apply (kz x p).symm.trans
    apply Iff.trans _ (lz y p)
    apply (act_links t x p).1.trans
    apply Iff.trans _ (act_links t y p).2.symm
    rcases act_dual t x y p o zero xy with ⟨a,b⟩|⟨a,b,_⟩
    · exact ⟨fun _ => b,fun _ => a⟩
    exact ⟨fun h => (a h).elim,fun h => (b h).elim⟩
  have loop := (hs_face_order s).2
  have ee := (lz _ _).mp loop
  have nn := (lz _ _).mp (((an_map w).1.2.2 en en).mp loop)
  have a := (pole en n).mpr nn
  have b := (pole (an_swap w en) e).mpr ee
  have dis (p : X) (h : K e p o) (g : K n p o) :=
    anchor_separate t g ((pole en p).mp h) zero zero
  have sep (p : X) (h : L e p o) (g : L n p o) :=
    anchor_separate t ((pole en p).mpr g) h zero zero
  obtain ⟨fk,fl⟩ := hs_face_of s
  exact ⟨n,⟨(row_complete fk first _ _ _ _).mpr ⟨o,a,b⟩,row_block fk first a dis e,
      row_block fk first b (fun p h g => dis p g h) n⟩,
    (row_complete fl second _ _ _ _).mpr ⟨o,ee,nn⟩,row_block fl second ee sep n⟩

#print axioms RowThree
#print axioms row_block
#print axioms row_sharp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
