import SignedExactExchangeProof
import SignedFocusCover

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q : X → X → Prop} {e o f : X}

/-- A transverse ray missing the reference column forces a contact
    on some ray. Move the blank away from the two rays and the column.
    Their preimages are then three columns. The two rays meet at the
    blank, so at most one of them can miss the reference column. -/
theorem hs_exact_quiet_axial (s : hs_focus Q e o)
    (off : ¬ Aligned Q e f) (quiet : sx_quiet Q f e) :
    ∃ x y, Aligned Q x y ∧ Q x y := by
  have miss {a : X} (fa : Aligned Q f a) (ae : Q a e) : False := by
    obtain ⟨t,r,et⟩ := rw_hit s.1 (rw_line.mpr fa) (s.1 _ _ ae)
    exact quiet t r et
  obtain ⟨z,ez,fz⟩ := hs_focus_meet s off
  have ze := s.1 _ _ ez
  rcases hs_focus_split s e z with along|out
  · exact ⟨e,z,along,ez⟩
  obtain ⟨b,eb,zb⟩ := hs_focus_meet s out
  have be := s.1 _ _ eb
  rcases hs_focus_decide s e b with same|apart
  · exact ⟨e,e,am_unit,(same e).mpr be⟩
  rcases hs_focus_decide s z b with same|diff
  · exact ⟨z,z,am_unit,(same z).mpr (s.1 _ _ zb)⟩
  -- Three distinct rows through z give a second live point on its ray.
  have ef : ¬ SameRow Q e f := fun r => off (rw_line.mp (.inl r))
  have fb : ¬ SameRow Q f b := fun r => miss (rw_line.mp (.inl r)) be
  have nz : ¬ Origin Q z := fun h => h e ze
  obtain ⟨v,nv,zv,sep⟩ := hs_focus_third s ef apart fb (.inr ⟨z,ez,fz,s.1 _ _ zb⟩) nz
  have ev : ¬ Aligned Q e v := fun h => out (hs_focus_join s nv h (total_aligned_flip zv))
  have fv : ¬ Aligned Q f v := fun h => miss (hs_focus_join s nv h (total_aligned_flip zv)) ze
  have ve : ¬ Q v e := fun h => sep (ge_touch zv ze h)
  obtain ⟨G,g,ov⟩ := hs_focus_hom s v
  obtain ⟨p,np,read⟩ := hs_focus_pull (x := z) (y := b) s g ov
    (fun tri => ve ((hs_focus_line s diff ze be).mp tri))
  have col {i a : X} (ia : G i a) : Q i p ↔ Q a e :=
    (read ia).trans (hs_focus_line s diff ze be)
  obtain ⟨q,_,left⟩ := hs_focus_ray s g ov fv
  obtain ⟨r,_,right⟩ := hs_focus_ray s g ov ev
  have qp : Aligned Q q p := by
    apply rw_align
    right
    rintro ⟨i,qi,pi⟩
    obtain ⟨a,ia⟩ := g.1 i
    exact miss ((left ia).mp (s.1 _ _ qi)) ((col ia).mp (s.1 _ _ pi))
  have qr : ¬ Aligned Q q r := by
    intro al
    obtain ⟨j,jo⟩ := g.2.1 o
    have qj := s.1 _ _ ((left jo).mpr (total_aligned_flip (hs_col_blank s.2.1 f)))
    have rj := s.1 _ _ ((right jo).mpr (total_aligned_flip (hs_col_blank s.2.1 e)))
    have row := ge_touch al qj rj
    obtain ⟨k,kf⟩ := g.2.1 f
    have qk := s.1 _ _ ((left kf).mpr am_unit)
    exact off ((right kf).mp (s.1 _ _ ((row k).mp qk)))
  have pr : ¬ Aligned Q p r := fun h => qr (hs_focus_join s np qp h)
  obtain ⟨i,pi,ri⟩ := hs_focus_meet s pr
  obtain ⟨a,ia⟩ := g.1 i
  exact ⟨e,a,(right ia).mp (s.1 _ _ ri),s.1 _ _ ((col ia).mp (s.1 _ _ pi))⟩

/-- On the same reference and blank, one transverse quiet ray replaces
    both the aligned contact and the outside direction in the test. -/
theorem hs_exact_quiet_iff :
    hs_exact_exchange Q e o ↔
      (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧
      (∃ f, ¬ Aligned Q e f ∧ sx_quiet Q f e) ∧
      (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
      (∀ a, Aligned Q e a → Origin Q a ∨ ∃ H J u, pmv_pair Q H J ∧ H e u ∧ H u a) ∧
      (∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x u y v z, (x=e ∨ x=o) →
        H x u → A u y → A x v → H v z → z=y) ∧
      ∃ G, hs_col_action Q G ∧ G o e := by
  apply hs_exact_exchange_parts.trans
  constructor
  · rintro ⟨sym,zero,ax,⟨b,away⟩,turn,root,swap,G,g,oe⟩
    have joint := (hs_exact_exchange_joint zero root swap).2
    have base : hs_focus Q e o :=
      ⟨sym,zero,fun al => hs_orbit_axes zero (hs_rectangle_single joint) al,turn,G,e,b,g,oe,away⟩
    obtain ⟨f,_,_,_,quiet,off⟩ := hs_focus_second base ax
    exact ⟨sym,zero,⟨f,off,quiet⟩,turn,root,swap,G,g,oe⟩
  rintro ⟨sym,zero,⟨b,away,quiet⟩,turn,root,swap,G,g,oe⟩
  have joint := (hs_exact_exchange_joint zero root swap).2
  have base : hs_focus Q e o :=
    ⟨sym,zero,fun al => hs_orbit_axes zero (hs_rectangle_single joint) al,turn,G,e,b,g,oe,away⟩
  exact ⟨sym,zero,hs_exact_quiet_axial base away quiet,⟨b,away⟩,turn,root,swap,G,g,oe⟩

#print axioms hs_exact_quiet_axial
#print axioms hs_exact_quiet_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
