import SignedShiftInverse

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

/-- Under the reference symmetry the transverse cover supplies
    the corresponding test in the opposite direction. -/
theorem hs_shift_dual (s : hs_local_plane Q e o f R) (x : X) :
    sx_quiet Q e x ↔ Aligned Q f x := by
  obtain ⟨ne,nf,ef,_⟩ := hs_shift_marks s
  have d := s.2.2.1.1
  have fe := s.2.2.2.1
  obtain ⟨a,ea⟩ := d.left e
  have na : ¬ Origin Q a := fun z => ne ((d.origin ea).mpr z)
  have read (y : X) : sx_quiet Q e y ↔ Aligned Q a y := by
    obtain ⟨b,by'⟩ := d.right y
    apply Iff.trans _ ((hs_shift_line s b).trans (ir_aligned d ea by'))
    exact ⟨rr_quiet d.flip fe by',rr_quiet d fe by'⟩
  obtain ⟨_,_,p,af⟩ := hs_shift_orbit s na nf ((read f).mp ef)
  apply (read x).trans
  exact ⟨fun h => total_aligned_flip ((p.1.2.2 af x).mp (total_aligned_flip h)),
    fun h => total_aligned_flip ((p.1.2.2 af x).mpr (total_aligned_flip h))⟩

theorem hs_shift_perp (s : hs_local_plane Q e o f R) (x : X) :
    ∃ k, ¬ Origin Q k ∧ sx_quiet Q k x := by
  obtain ⟨a,V,d,xa,ea⟩ := hs_shift_turn s x
  obtain ⟨k,kf⟩ := d.right f
  exact ⟨k,fun z => (hs_shift_marks s).2.1 ((d.origin kf).mp z),
    rr_quiet d.flip kf xa ((hs_shift_line s a).mpr ea)⟩

/-- Reverse the empty contact test at a live point. -/
theorem hs_shift_empty (s : hs_local_plane Q e o f R)
    (ny : ¬ Origin Q y) (h : sx_quiet Q x y) : sx_quiet Q y x := by
  intro t rt xt
  obtain ⟨_,_,m,yt⟩ := hs_shift_orbit s ny (fun z => z x (s.1 _ _ xt)) (rw_align rt)
  obtain ⟨b,bx⟩ := m.2.1.2.1 x
  obtain ⟨a,ra,row⟩ := total_aligned_flip (m.2.1.aligned bx)
  exact h a ra (s.1 _ _ ((row y).mpr (((sc_swap s.1 m).2.2 bx yt).mpr xt)))

/-- Two live directions distinguish every nonblank row if one
    direction has a contact along the axis perpendicular to the other. -/
theorem hs_shift_detect (s : hs_local_plane Q e o f R)
    (hit : ∃ t, Radial Q e t ∧ Q k t) : Detects Q f k := by
  intro a off b ab
  obtain ⟨t,et,kt⟩ := hit
  have ea := (hs_shift_line s a).mp (fun u fu => off u (.inl fu))
  obtain ⟨_,_,h,ea'⟩ := (hs_shift_axis s ea).resolve_left (fun z => z b ab)
  have ta := (h.1.2.2 ea' t).mp (total_aligned_flip (rw_align et))
  obtain ⟨H,G,p,tToA⟩ :=
    hs_shift_orbit s (fun z => z k (s.1 _ _ kt)) (fun z => z b ab) ta
  obtain ⟨v,kv⟩ := p.2.1.1 k
  have av := (p.2.2 tToA kv).mp (s.1 _ _ kt)
  obtain ⟨u,ku,au⟩ := rw_hit s.1 (rw_line.mpr (p.2.1.aligned kv)) av
  exact off u (.inr ku) au

/-- A point touching f cannot stay in its own row when the blank
    goes to e. Otherwise the reading shared with the blank would
    also have to be shared with e. -/
theorem hs_shift_no_fixed (s : hs_local_plane Q e o f R)
    (p : Generation.Parallel Q N) (oe : N o e)
    (xf : Q x f) (xy : N x y) (same : SameRow Q x y) : False := by
  obtain ⟨k,nk,kx⟩ := hs_shift_perp s x
  have low : Same Q k o x := fun t rt =>
    ⟨fun h => (s.2.1 t h).elim,fun h => (kx t rt h).elim⟩
  have high := (p.compare nk oe xy).mp low
  have ke : sx_quiet Q k e :=
    fun t rt et => kx t rt ((same t).mpr ((high t rt).mp et))
  have ek := hs_shift_empty s (hs_shift_marks s).1 ke
  obtain ⟨_,_,h,fk⟩ := hs_shift_orbit s (hs_shift_marks s).2.1 nk ((hs_shift_dual s k).mp ek)
  have sk := rsl_read s.1 (rb_shift_back h) fk low
  exact s.2.1 f ((sk f (.inl rfl)).mpr xf)

#print axioms hs_shift_dual
#print axioms hs_shift_perp
#print axioms hs_shift_empty
#print axioms hs_shift_detect
#print axioms hs_shift_no_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
