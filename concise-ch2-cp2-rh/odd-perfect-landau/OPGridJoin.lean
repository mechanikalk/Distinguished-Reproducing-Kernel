import OPGridPower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {H J : X → X → Prop}

/-- Recover the former load and the increment from a visit. -/
theorem op_grid_old (w : rw_marked Q e o f M D P)
    (next : OPGridInc Q e H r i b) :
    ∃ a k, H i a ∧ IntrinsicSum Q a k b ∧
      (SameRow Q k o ∨ SameRow Q i r ∧ SameRow Q k e) := by
  obtain ⟨a,hit,⟨ir,ae⟩|⟨_,ab⟩⟩ := next
  · exact ⟨a,e,hit,ae,.inr ⟨ir,am_refl⟩⟩
  exact ⟨a,o,hit,(rc_add_zero w am_refl).mpr ab,.inl am_refl⟩

/-- When both readings agree, the distance must carry two
    copies of p. A common factor by itself would not suffice. -/
theorem op_grid_join (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (hp : rc_count Q e o p) (pp : am_mul Q e o p p q)
    (hy : rc_count Q e o y) (xy : am_mul Q e o x y z)
    (old : ∀ a b, H i a → J j b → OPGridPower Q e o p a b x)
    (left : OPGridInc Q e H r i c) (right : OPGridInc Q e J s j d)
    (one : SameRow Q i r ∨ SameRow Q j s → CountDvd Q e o p y)
    (both : SameRow Q i r → SameRow Q j s → CountDvd Q e o q y) :
    OPGridPower Q e o p c d z := by
  obtain ⟨a,k,ia,ak,hk⟩ := op_grid_old w left
  obtain ⟨b,l,jb,bl,hl⟩ := op_grid_old w right
  have pe := rpow_one w (cd_axis w hp)
  refine op_grid_power_mul w hp (old a b ia jb) ?_ ak bl xy
  rcases hk with ko|⟨ir,ke⟩
  · rcases hl with lo|⟨js,le⟩
    · exact op_grid_power_zero w hp hy ko lo
    exact ⟨e,p,an_swap w ((rc_add_zero w ko).mpr le),pe,one (.inr js)⟩
  rcases hl with lo|⟨js,le⟩
  · exact ⟨e,p,(rc_add_zero w lo).mpr ke,pe,one (.inl ir)⟩
  exact ⟨t,q,(ag_rows w ke le am_refl).mpr two,rpow_succ pe two pp,both ir js⟩

#print axioms op_grid_old
#print axioms op_grid_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
