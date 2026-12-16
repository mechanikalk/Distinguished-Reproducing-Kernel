import SignedFocusUnique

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

/-- Propagate one axial contact, regardless of its position. -/
theorem hs_focus_axial (s : hs_focus Q e o) (axial : ∃ x y, Aligned Q x y ∧ Q x y)
    (nk : ¬ Origin Q k) : ∃ u, Aligned Q k u ∧ Q k u := by
  obtain ⟨x,y,xy,hit⟩ := axial
  obtain ⟨_,_,_,a,d,xa,h,ea⟩ := hs_focus_path s (x := x) (fun z => z y hit)
  obtain ⟨b,ab,q⟩ := hs_ray_bridge d xa xy hit
  obtain ⟨c,ec,r⟩ := hs_ray_pair (rb_shift_back h) ea ab q
  obtain ⟨_,_,_,t,g,kt,p,et⟩ := hs_focus_path s nk
  obtain ⟨u,tu,v⟩ := hs_ray_pair p et ec r
  exact hs_ray_bridge g.flip kt tu v

/-- If x has no visibly different live point yet, compare x with
    its axial contact. The remaining case gives self-contact. -/
theorem hs_focus_self (s : hs_focus Q e o) (axial : ∃ x y, Aligned Q x y ∧ Q x y)
    (nx : ¬ Origin Q x) (nk : ¬ Origin Q k) :
    Q x x ∨ ∃ u, ¬ Origin Q u ∧ Aligned Q k u ∧ ¬ SameRow Q k u := by
  obtain ⟨a,xa,hit⟩ := hs_focus_axial s axial nx
  rcases hs_focus_decide s x a with eq|diff
  · exact .inl ((rw_column s.1 eq).mpr hit)
  exact .inr (hs_focus_spread s nx (fun z => z x (s.1 _ _ hit)) xa diff nk)

/-- Two unaligned, self-contacting points cannot touch each other.
    Their common contact must be a third row. -/
theorem hs_focus_rich (s : hs_focus Q e o) (axial : ∃ x y, Aligned Q x y ∧ Q x y)
    (nk : ¬ Origin Q k) :
    ∃ u, ¬ Origin Q u ∧ Aligned Q k u ∧ ¬ SameRow Q k u := by
  obtain ⟨_,x,y,_,_,off⟩ := s.2.2.2.2
  obtain ⟨t,xt,yt⟩ := hs_focus_meet s off
  have nx : ¬ Origin Q x := fun z => z t xt
  have ny : ¬ Origin Q y := fun z => z t yt
  rcases hs_focus_self s axial nx nk with xx|done'
  · rcases hs_focus_self s axial ny nk with yy|done'
    · have diff : ¬ SameRow Q x y := fun row => off (rw_line.mp (.inl row))
      have miss : ¬ Q x y := fun xy => diff (hs_focus_unique s diff xx (s.1 _ _ xy) xy yy)
      rcases hs_focus_self s axial (x := t) (fun z => z x (s.1 _ _ xt)) nk with tt|done'
      · have tx := s.1 _ _ xt
        have ty := s.1 _ _ yt
        exact hs_focus_third s diff (fun row => miss ((row y).mpr ty))
          (fun row => miss (s.1 _ _ ((row x).mpr tx))) (.inr ⟨t,xt,yt,tt⟩) nk
      exact done'
    exact done'
  exact done'

/-- Two different points on an outside ray have different common
    contacts with the chosen point. Otherwise their rows coincide. -/
theorem hs_focus_wide (s : hs_focus Q e o) (axial : ∃ x y, Aligned Q x y ∧ Q x y)
    (nk : ¬ Origin Q k) : ∃ x y, Q x k ∧ Q y k ∧ ¬ SameRow Q x y := by
  obtain ⟨a,off⟩ := hs_focus_outside s nk
  obtain ⟨x,kx,ax⟩ := hs_focus_meet s off
  have na : ¬ Origin Q a := fun z => z x ax
  obtain ⟨b,nb,ab,diff⟩ := hs_focus_rich s axial na
  obtain ⟨y,ky,by'⟩ := hs_focus_meet s (x := k) (y := b)
    (fun kb => off (hs_focus_join s nb kb (total_aligned_flip ab)))
  exact ⟨x,y,s.1 _ _ kx,s.1 _ _ ky,
    fun eq => diff (ge_touch ab ((rw_column s.1 eq).mp ax) by')⟩

#print axioms hs_focus_axial
#print axioms hs_focus_self
#print axioms hs_focus_rich
#print axioms hs_focus_wide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
