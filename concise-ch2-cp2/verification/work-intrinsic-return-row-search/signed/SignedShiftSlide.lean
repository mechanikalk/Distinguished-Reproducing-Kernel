import SignedShiftLines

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

/-- Transport the empty readings of one row to a pair of arbitrary
    points. The direction on which they agree stays live. -/
theorem hs_shift_join (s : hs_local_plane Q e o f R)
    (m : pmx_map Q M) (oe : M o e) (x y : X) :
    ∃ k, ¬ Origin Q k ∧ Same Q k x y := by
  obtain ⟨_,p,ox⟩ := hs_shift_all s m oe x
  obtain ⟨z,zy⟩ := p.onto y
  obtain ⟨k,nk,kz⟩ := hs_shift_perp s z
  exact ⟨k,nk,(p.compare nk ox zy).mp
    (fun t rt => ⟨fun h => (s.2.1 t h).elim,fun h => (kz t rt h).elim⟩)⟩

/-- The k-reading of any point occurs at a point touching f.
    First move a known contact back to the blank. -/
theorem hs_shift_meet (s : hs_local_plane Q e o f R) (m : pmx_map Q M) (oe : M o e)
    (nk : ¬ Origin Q k) (hit : ∃ t, Radial Q e t ∧ Q k t) (uf : Q u f) (x : X) :
    ∃ b, Q b f ∧ Same Q k x b := by
  obtain ⟨T,p,ou⟩ := hs_shift_all s m oe u
  obtain ⟨y,yx⟩ := p.onto x
  have finish {a : X} (fa : sx_quiet Q f a) (ya : Same Q k y a) :
      ∃ b, Q b f ∧ Same Q k x b := by
    obtain ⟨b,ab⟩ := p.total a
    have ub := (p.compare (hs_shift_marks s).2.1 ou ab).mp
      (fun t r => ⟨fun h => (s.2.1 t h).elim,fun h => (fa t r h).elim⟩)
    exact ⟨b,(ub f (.inl rfl)).mp uf,(p.compare nk yx ab).mp ya⟩
  rcases hs_shift_test s nk y with ⟨b,rb,yb⟩|quiet
  · obtain ⟨t,rt,kt⟩ := hit
    obtain ⟨_,_,h,kb⟩ := hs_shift_orbit s nk (fun z => z _ (s.1 _ _ yb)) (rw_align rb)
    obtain ⟨v,tv⟩ := h.2.1.1 t
    have ev := (h.2.1.2.2 tv e).mp (rw_align rt)
    have vb := s.1 _ _ ((h.2.2 kb tv).mp kt)
    exact finish ((hs_shift_line s v).mpr ev)
      (rsl_read s.1 (rb_shift_back h) kb (rb_shift_meet s.1 yb vb))
  exact finish (fun t _ => s.2.1 t)
    (fun t r => ⟨fun h => (quiet t r h).elim,fun h => (s.2.1 t h).elim⟩)

/-- If one contact with f survives the displacement, then every
    point and its image give the same readings along the full line. -/
theorem hs_shift_single (s : hs_local_plane Q e o f R) (m : pmx_map Q M)
    (oe : M o e) (uv : M u v) (uf : Q u f) (vf : Q v f) : Slide Q f M := by
  have p := hs_shift_reflect s m oe m
  obtain ⟨ne,nf,_,_⟩ := hs_shift_marks s
  refine ⟨p,?_⟩
  intro x y xy
  obtain ⟨k,nk,same⟩ := hs_shift_join s m oe x y
  rcases hs_shift_test s ne k with hit|quiet
  · obtain ⟨b,bf,r⟩ := hs_shift_meet s m oe nk hit uf x
    obtain ⟨z,bz⟩ := p.total b
    have low := (p.compare nk xy bz).mp r
    have bk : Same Q k b z := link (flip r) (link same low)
    have zf := (rb_shift_row s.1 p (fun _ => ⟨u,v,uv,uf,vf⟩) bz).mp bf
    obtain ⟨_,move,mb⟩ := hs_shift_all s m oe b
    have row := detects_row (hs_shift_detect s hit) s.1 s.2.1 nf nk move mb
      (rb_shift_meet s.1 bf zf) bk
    exact (hs_shift_no_fixed s p oe bf bz row).elim
  obtain ⟨_,_,h,fk⟩ := hs_shift_orbit s nf nk ((hs_shift_dual s k).mp quiet)
  exact rsl_read s.1 (rb_shift_back h) fk same

theorem hs_shift_single_iff (s : hs_local_plane Q e o f R) (m : pmx_map Q M)
    (oe : M o e) : Slide Q f M ↔ ∃ u v, M u v ∧ Q u f ∧ Q v f := by
  constructor
  · intro slide
    obtain ⟨t,_,ft⟩ := (s.2.2.2.2.2.1 f).resolve_right s.2.2.2.2.1
    obtain ⟨v,tv⟩ := m.1 t
    have tf := s.1 _ _ ft
    exact ⟨t,v,tv,tf,(slide.along tv f (.inl rfl)).mp tf⟩
  rintro ⟨u,v,uv,uf,vf⟩
  exact hs_shift_single s m oe uv uf vf

/-- Precompose with one paired motion. It fixes the blank and
    matches a column contact in the preimage of a transverse contact.
    No contact is required of the initial displacement. -/
theorem hs_shift_correct (s : hs_local_plane Q e o f R) (m : pmx_map Q M) (oe : M o e) :
    ∃ H G, sc_pair Q H G ∧ H o o ∧ Slide Q f (Chain H M) := by
  obtain ⟨_,nf,_,quiet⟩ := hs_shift_marks s
  obtain ⟨x,_,fx⟩ := (s.2.2.2.2.2.1 f).resolve_right s.2.2.2.2.1
  have xf := s.1 _ _ fx
  obtain ⟨b,bx⟩ := m.2.1 x
  have pos : ¬ sx_quiet Q f b := by
    intro q
    have same : Same Q f o b := fun t r =>
      ⟨fun h => (s.2.1 t h).elim,fun h => (q t r h).elim⟩
    exact quiet f (.inl rfl) ((m.2.2 nf oe bx same f (.inl rfl)).mpr xf)
  obtain ⟨t,r,bt⟩ := (hs_shift_test s nf b).resolve_right pos
  obtain ⟨V,U,d,ft⟩ := hs_shift_orbit s nf (fun h => h _ (s.1 _ _ bt)) (rw_align r)
  obtain ⟨z,xz⟩ := d.2.1.1 x
  obtain ⟨y,zy⟩ := m.1 z
  have du := sc_swap s.1 d
  have zt := (du.2.2 xz ft).mp xf
  have bz := rsl_read s.1 (rb_shift_back d) ft (rb_shift_meet s.1 bt zt)
  have yf := (m.2.2 nf bx zy bz f (.inl rfl)).mp xf
  obtain ⟨i,oi⟩ := du.1.1 o
  obtain ⟨H,h,sat⟩ := ge_saturate du
  have oo := sat _ _ _ oi (hs_shift_blank ((sc_origin du oi).mp s.2.1) s.2.1)
  have xy : Chain H M x y := ⟨z,sat _ _ _ xz (fun _ => Iff.rfl),zy⟩
  have motion := pmx_join (pmx_of (hs_shift_parallel s h)) m
  exact ⟨H,V,h,oo,hs_shift_single s motion ⟨o,oo,oe⟩ xy xf yf⟩

#print axioms hs_shift_join
#print axioms hs_shift_meet
#print axioms hs_shift_single
#print axioms hs_shift_single_iff
#print axioms hs_shift_correct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
