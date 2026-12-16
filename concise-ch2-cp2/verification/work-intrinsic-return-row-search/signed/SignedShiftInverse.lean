import SignedShiftForward

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Place a preimage of the blank, then compensate for the preimage
    of e. Every remaining placement is rigid. This gives an inverse
    on rows before there is a slide. -/
theorem hs_shift_inverse (s : hs_local_plane Q e o f R)
    (m : pmx_map Q M) (oe : M o e) (p : pmx_map Q P) :
    ∃ H, pmx_map Q H ∧ ∀ x y, Chain H P x y → SameRow Q x y := by
  obtain ⟨a,ao⟩ := p.2.1 o
  obtain ⟨T,t,oa⟩ := hs_shift_place s m oe a
  have n := pmx_join t p
  have oo : Chain T P o o := ⟨a,oa,ao⟩
  obtain ⟨b,be⟩ := n.2.1 e
  have eb := total_aligned_flip (hs_shift_straight s n oo be)
  rcases hs_shift_axis s eb with blank|⟨A,B,h,hb⟩
  · have row := pmx_row s.1 n oo be (hs_shift_blank s.2.1 blank)
    exact False.elim ((hs_shift_marks s).1 (fun v ev => s.2.1 v ((row v).mpr ev)))
  obtain ⟨u,ou⟩ := h.1.1 o
  obtain ⟨G,g,sat⟩ := ge_saturate h
  have l := pmx_of (hs_shift_parallel s g)
  have hold := sat _ _ _ ou (hs_shift_blank ((sc_origin h ou).mp s.2.1) s.2.1)
  have gb := sat _ _ _ hb (fun _ => Iff.rfl)
  refine ⟨_,pmx_join l t,?_⟩
  rintro x y ⟨c,⟨i,xi,ic⟩,cy⟩
  exact hs_shift_rigid s (pmx_join l n) ⟨o,hold,oo⟩ ⟨b,gb,be⟩ ⟨i,xi,c,ic,cy⟩

/-- The missing direction of comparison is forced for every
    forward map, including a map unrelated to the displacement. -/
theorem hs_shift_reflect (s : hs_local_plane Q e o f R)
    (m : pmx_map Q M) (oe : M o e) (p : pmx_map Q P) : Generation.Parallel Q P := by
  obtain ⟨H,h,fix⟩ := hs_shift_inverse s m oe p
  refine ⟨p.1,p.2.1,?_⟩
  intro k x y u v nk xu yv
  refine ⟨p.2.2 nk xu yv,?_⟩
  intro same
  obtain ⟨a,ax⟩ := h.2.1 x
  obtain ⟨b,by'⟩ := h.2.1 y
  have au := fix a u ⟨x,ax,xu⟩
  have bv := fix b v ⟨y,by',yv⟩
  exact h.2.2 nk ax by' (fun t rt => (au t).trans ((same t rt).trans (bv t).symm))

/-- The reverse relation is an inverse for both orders on rows.
    Several names of the same row can still be interchanged. -/
theorem hs_shift_reverse (s : hs_local_plane Q e o f R)
    (m : pmx_map Q M) (oe : M o e) (p : pmx_map Q P) :
    pmx_map Q (fun y x => P x y) ∧
      ∀ {x y u v}, P x u → P y v → (SameRow Q x y ↔ SameRow Q u v) := by
  have back := pmx_of (parallel_reverse (hs_shift_reflect s m oe p))
  exact ⟨back,fun xu yv => ⟨pmx_row s.1 p xu yv,pmx_row s.1 back xu yv⟩⟩

theorem hs_shift_all (s : hs_local_plane Q e o f R)
    (m : pmx_map Q M) (oe : M o e) (x : X) :
    ∃ T, Generation.Parallel Q T ∧ T o x := by
  obtain ⟨T,t,ox⟩ := hs_shift_place s m oe x
  exact ⟨T,hs_shift_reflect s m oe t,ox⟩

#print axioms hs_shift_inverse
#print axioms hs_shift_reflect
#print axioms hs_shift_reverse
#print axioms hs_shift_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
