import SignedColRows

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

/-- On the weaker plane, any live direction can replace the
    reference direction before any movement of the blank is known. -/
theorem hs_local_rebase (s : hs_local_plane Q e o f R)
    (nk : ¬ Origin Q k) (zero : Origin Q z) (d : Bridge Q Q T) (lk : T l k)
    (quiet : sx_quiet Q l k) : hs_local_plane Q k z l T := by
  have nl : ¬ Origin Q l := fun h => nk ((d.origin lk).mp h)
  refine ⟨s.1,zero,⟨d,quiet⟩,lk,?_,?_,?_,?_⟩
  · intro al
    obtain ⟨a,la,hit⟩ := hs_col_axis s nl
    obtain ⟨t,r,lt⟩ := rw_hit s.1 (rw_line.mpr la) hit
    exact hs_col_right s quiet nk al t r lt
  · intro x
    rcases hs_shift_test s nl x with hit|qx
    · exact .inl hit
    exact .inr (hs_col_quiet s nl quiet qx)
  · intro x _
    obtain ⟨b,U,h,kb,eb⟩ := hs_shift_turn s k
    obtain ⟨c,V,g,xc,ec⟩ := hs_shift_turn s x
    obtain ⟨a,ac⟩ := h.right c
    have bc := hs_col_join s (hs_shift_marks s).1 (total_aligned_flip eb) ec
    exact ⟨a,_,bridge_chain g h.flip,⟨c,xc,ac⟩,(ir_aligned h kb ac).mpr bc⟩
  intro a ka
  rcases hs_col_status s a with za|na
  · exact .inl (hs_shift_blank zero za)
  obtain ⟨_,_,h,step⟩ := hs_shift_orbit s nk na ka
  exact .inr ⟨_,_,pmv_of h,step⟩

/-- Move k onto the original axis. Pull its preimage on the other
    axis back by the same change of direction. Only the new pair
    has to be perpendicular, and the new symmetry can depend on k. -/
theorem hs_local_any (s : hs_local_plane Q e o f R) (nk : ¬ Origin Q k) :
    ∃ l T, hs_local_plane Q k o l T := by
  obtain ⟨a,V,d,ka,ea⟩ := hs_shift_turn s k
  have p := s.2.2.1.1
  obtain ⟨t,ta⟩ := p.right a
  obtain ⟨l,lt⟩ := d.right t
  have ft := (ir_aligned p s.2.2.2.1 ta).mpr ea
  have na : ¬ Origin Q a := fun h => nk ((d.origin ka).mpr h)
  have nt : ¬ Origin Q t := fun h => na ((p.origin ta).mp h)
  have af := hs_shift_empty s na ((hs_shift_line s a).mpr ea)
  have quiet := hs_shift_empty s nt (hs_col_right s af (hs_shift_marks s).2.1 ft)
  exact ⟨l,_,hs_local_rebase s nk s.2.1 (bridge_chain (bridge_chain d p) d.flip)
    ⟨a,⟨t,lt,ta⟩,ka⟩ (rr_quiet d.flip lt ka quiet)⟩

theorem hs_col_rebase (s : hs_shift_plane Q e o f R)
    (nk : ¬ Origin Q k) (zero : Origin Q z) (rot : hs_perp_motion Q T) (lk : T l k) :
    hs_shift_plane Q k z l T := by
  have quiet : sx_quiet Q l k := fun t r kt =>
    rot.2 l k lk t (total_aligned_flip (rw_align r)) (s.1 _ _ kt)
  have base := hs_local_rebase (hs_local_forget s) nk zero rot.1 lk quiet
  exact ⟨s.1,zero,rot,base.2.2.2⟩

theorem hs_col_any (s : hs_shift_plane Q e o f R) (nk : ¬ Origin Q k) :
    ∃ l, hs_shift_plane Q k o l R := by
  obtain ⟨l,lk⟩ := s.2.2.1.1.right k
  exact ⟨l,hs_col_rebase s nk s.2.1 s.2.2.1 lk⟩

#print axioms hs_local_rebase
#print axioms hs_local_any
#print axioms hs_col_rebase
#print axioms hs_col_any
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
