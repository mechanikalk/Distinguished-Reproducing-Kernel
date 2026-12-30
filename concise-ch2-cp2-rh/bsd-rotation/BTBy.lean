import BTOriginal
import BTCompanion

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- A divisor represents the full square class of the position. -/
theorem bt_by (w : rw_marked Q e o f M D P)
    {L₀ : X → Prop} (law : BNLaw Q e o L₀)
    (nr : ¬ SameRow Q r o) (rep : BFBy Q e o g r) :
    L₀ r ↔ L₀ g := by
  obtain ⟨s,⟨b,hb,bb⟩,gs⟩ := rep
  have ns := fun so => nr ((am_zero w gs).mpr (.inr so))
  have hs := zr_mul w hb hb bb
  exact (law.2 s g r hs ns (law.1 s ⟨b,hb,bb⟩) (aq_comm w gs (zr_axis w hs))).symm

/-- On the companion the opposite position has negative sign
    and cannot itself be a square. -/
theorem bt_positive (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (jf : IntrinsicSum Q J F o)
    (vz : am_mul Q e o V Z F) (nv : ¬ SameRow Q V o) (nz : ¬ SameRow Q Z o)
    (hg : rc_count Q e o g) (rep : BFBy Q e o g V ∨ BFBy Q e o g Z) :
    (BPSquare Q e o V ∨ BPSquare Q e o Z) ↔ BPSquare Q e o g := by
  have zero := fun (pv : ro_real_square Q e o V) (pz : ro_real_square Q e o Z) =>
    nJ (ro_proper w (roc_nonnegative w hJ) (ro_product w pv pz vz) jf).1
  have pos : ∀ x, BFBy Q e o g x → ro_real_square Q e o x := by
    rintro x ⟨_,⟨b,hb,bb⟩,gs⟩
    exact ro_product w (roc_nonnegative w hg) ⟨b,zr_real w hb,bb⟩ gs
  rcases rep with l|r
  · have test := bt_by w (bn_square w) nv l
    refine ⟨?_,fun sq => .inl (test.mpr sq)⟩
    rintro (sq|⟨b,hb,bb⟩)
    · exact test.mp sq
    exact (zero (pos V l) ⟨b,zr_real w hb,bb⟩).elim
  have test := bt_by w (bn_square w) nz r
  refine ⟨?_,fun sq => .inr (test.mpr sq)⟩
  rintro (⟨b,hb,bb⟩|sq)
  · exact (zero ⟨b,zr_real w hb,bb⟩ (pos Z r)).elim
  exact test.mp sq

#print axioms bt_by
#print axioms bt_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
