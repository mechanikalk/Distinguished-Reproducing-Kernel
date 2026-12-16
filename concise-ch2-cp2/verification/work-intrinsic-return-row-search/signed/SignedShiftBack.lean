import SignedShiftReading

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

/-- All live directions silent at the same live point lie on one line. -/
theorem hs_shift_silent (s : hs_local_plane Q e o f R) (nz : ¬ Origin Q z)
    (nk : ¬ Origin Q k) (kz : sx_quiet Q k z) (uz : sx_quiet Q u z) : Aligned Q k u := by
  obtain ⟨a,_,d,za,ea⟩ := hs_shift_turn s z
  have na : ¬ Origin Q a := fun h => nz ((d.origin za).mpr h)
  obtain ⟨_,_,p,ha⟩ := (hs_shift_axis s ea).resolve_left na
  have line {x b : X} {V : X → X → Prop} (h : Bridge Q Q V) (za' : V z a)
      (xb : V x b) (quiet : sx_quiet Q x z) : Aligned Q f b := by
    have ab := hs_shift_empty s na (rr_quiet h xb za' quiet)
    have low : Same Q a o b := fun t r =>
      ⟨fun hit => (s.2.1 t hit).elim,fun hit => (ab t r hit).elim⟩
    have eb := rsl_read s.1 (rb_shift_back p) ha low
    exact (hs_shift_dual s b).mp (fun t r hit => s.2.1 t ((eb t r).mpr hit))
  obtain ⟨b,kb⟩ := d.left k
  obtain ⟨c,uc⟩ := d.left u
  have nb : ¬ Origin Q b := fun h => nk ((d.origin kb).mpr h)
  obtain ⟨_,_,h,fb⟩ := hs_shift_orbit s (hs_shift_marks s).2.1 nb (line d za kb kz)
  exact (ir_aligned d kb uc).mpr
    (total_aligned_flip ((h.1.2.2 fb c).mp (total_aligned_flip (line d za uc uz))))

/-- Apply a candidate to a point on the second axis. The two
    resulting readings produce a common contact for the references. -/
theorem hs_shift_cross (s : hs_local_plane Q e o f R)
    (all : ∀ x, ∃ y, hs_shift_point Q e o f x y) : ∃ k, Q k e ∧ Q k f := by
  obtain ⟨ne,nf,_⟩ := hs_shift_marks s
  obtain ⟨t,r,et⟩ := hs_shift_axial s
  obtain ⟨x,fx',fx⟩ := (s.2.2.2.2.2.1 f).resolve_right s.2.2.2.2.1
  obtain ⟨H,G,h,ht⟩ := (hs_shift_axis s (rw_align r)).resolve_left
    (fun z => z _ (s.1 _ _ et))
  obtain ⟨a,ax⟩ := h.1.2.1 x
  have ea := (hs_shift_dual s a).mpr ((h.1.2.2 ax f).mpr (rw_align fx'))
  obtain ⟨b,ab⟩ := all a
  have eb := ab.1.2 e ne (fun u ru =>
    ⟨fun hit => (s.2.1 u hit).elim,fun hit => (ea u ru hit).elim⟩)
  obtain ⟨k,bk⟩ := h.1.1 b
  have p := hs_shift_parallel s h
  have tk := (p.compare ne ht bk).mp eb
  have xk := (p.compare nf ax bk).mp ab.1.1
  exact ⟨k,(tk e (.inl rfl)).mp (s.1 _ _ et),(xk f (.inl rfl)).mp (s.1 _ _ fx)⟩

/-- The perpendicular of the common contact, adjusted on its line,
    gives a transverse corner whose destination is f. -/
theorem hs_shift_before (s : hs_local_plane Q e o f R)
    (all : ∀ x, ∃ y, hs_shift_point Q e o f x y) :
    ∃ z, ¬ Aligned Q e z ∧ hs_shift_corner Q e o f z f := by
  obtain ⟨k,ke,kf⟩ := hs_shift_cross s all
  have nk : ¬ Origin Q k := fun h => h e ke
  obtain ⟨j,nj,jk⟩ := hs_shift_perp s k
  have kj := hs_shift_empty s nk jk
  obtain ⟨ne,nf,_⟩ := hs_shift_marks s
  have off : ¬ Aligned Q e j := by
    intro ej
    obtain ⟨_,_,p,je⟩ := hs_shift_orbit s nj ne (total_aligned_flip ej)
    exact oc_quiet s.1 p je kj k (.inl rfl) (s.1 _ _ ke)
  obtain ⟨v,fv,jv⟩ := (s.2.2.2.2.2.1 j).resolve_right off
  obtain ⟨t,r,ft⟩ := (s.2.2.2.2.2.1 f).resolve_right s.2.2.2.2.1
  obtain ⟨_,_,g,fv'⟩ := hs_shift_orbit s nf (fun h => h j (s.1 _ _ jv)) (rw_align fv)
  obtain ⟨_,_,m,ht⟩ := hs_shift_orbit s nf (fun h => h _ (s.1 _ _ ft)) (rw_align r)
  have p := sc_join (rb_shift_back g) m
  obtain ⟨z,jz⟩ := p.2.1.1 j
  have zt := ((sc_swap s.1 p).2.2 jz ⟨f,fv',ht⟩).mp jv
  have kz := oc_quiet s.1 (sc_swap s.1 p) jz kj
  refine ⟨z,fun h => (hs_shift_line s z).mpr h t r zt,
    rsl_read s.1 (rb_shift_back m) ht (rb_shift_meet s.1 zt ft),?_⟩
  intro u nu low
  have uz : sx_quiet Q u z := fun b rb hit => s.2.1 b ((low b rb).mpr hit)
  have ku := hs_shift_silent s (fun h => h t zt) nk kz uz
  obtain ⟨_,_,g,step⟩ := hs_shift_orbit s nk nu ku
  exact rsl_read s.1 g step (rb_shift_meet s.1 (s.1 _ _ ke) (s.1 _ _ kf))

theorem hs_shift_project (s : hs_local_plane Q e o f R) (x : X) :
    ∃ a, Aligned Q e a ∧ Same Q e a x := by
  have ne := (hs_shift_marks s).1
  rcases hs_shift_test s ne x with ⟨t,r,xt⟩|quiet
  · obtain ⟨v,rv,ev⟩ := hs_shift_axial s
    obtain ⟨_,_,p,et⟩ := hs_shift_orbit s ne (fun h => h _ (s.1 _ _ xt)) (rw_align r)
    obtain ⟨a,va⟩ := p.2.1.1 v
    have ta := (p.2.2 et va).mp ev
    exact ⟨a,(p.2.1.2.2 va e).mp (rw_align rv),
      rsl_read s.1 (rb_shift_back p) et (rb_shift_meet s.1 (s.1 _ _ ta) xt)⟩
  exact ⟨o,(hs_shift_line s o).mp (fun t _ => s.2.1 t),
    fun t r => ⟨fun h => (s.2.1 t h).elim,fun h => (quiet t r h).elim⟩⟩

/-- Project the transverse corner onto the first axis. Its image
    agrees with both the blank and f on e, so it is blank. -/
theorem hs_shift_preimage (s : hs_local_plane Q e o f R)
    (all : ∀ x, ∃ y, hs_shift_point Q e o f x y) :
    ∃ g, Aligned Q e g ∧ ¬ Origin Q g ∧ hs_shift_point Q e o f g o := by
  obtain ⟨ne,_,ef,_⟩ := hs_shift_marks s
  obtain ⟨z,off,corner⟩ := hs_shift_before s all
  obtain ⟨g,eg,gz⟩ := hs_shift_project s z
  obtain ⟨a,ga⟩ := all g
  have af := ga.2 z f off corner e ne gz
  have ao : Same Q e a o := fun t r =>
    ⟨fun h => (ef t r ((af t r).mp h)).elim,fun h => (s.2.1 t h).elim⟩
  have row := hs_shift_pin s ne (hs_shift_axial s) ((hs_shift_track s ga.1.1).mp eg)
    ((hs_shift_line s o).mp (fun t _ => s.2.1 t)) ao
  have go := hs_shift_close ga row
  refine ⟨g,eg,?_,go⟩
  intro blank
  obtain ⟨t,r,et⟩ := hs_shift_axial s
  have low := go.1.2 e ne (fun u _ => hs_shift_blank s.2.1 blank u)
  exact s.2.1 t ((low t r).mp et)

#print axioms hs_shift_silent
#print axioms hs_shift_cross
#print axioms hs_shift_before
#print axioms hs_shift_project
#print axioms hs_shift_preimage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
