import RHEarlyConjMove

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Locate an axial value and its adjoint as the two readings of
    one point. All such points are silent on the perpendicular of
    the translated transverse mark. -/
theorem early_conj_point (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (fp : N f p) (pd : R p d) (ea : Aligned Q e a) :
    ∃ b x y, RawRead Q e a e b ∧ R x y ∧ Same Q e a x ∧ Same Q e b y ∧ Same Q d x o := by
  rcases contact_reach sym loop run ea with za|⟨H,G,h,k⟩
  · obtain ⟨y,oy⟩ := rot.1.left o
    have zy := (rot.1.origin oy).mp zero
    refine ⟨o,o,y,⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),?_,.inl zero⟩,oy,?_,?_,fun _ _ => Iff.rfl⟩
    · intro U V pair i j ai _
      have zi := (sc_origin (repeat_paired.mp pair) ai).mp za
      exact ⟨fun q => (zi e q).elim,fun q => (zero j (sym _ _ q)).elim⟩
    · exact fun t _ => ⟨fun q => (za t q).elim,fun q => (zero t q).elim⟩
    exact fun t _ => ⟨fun q => (zero t q).elim,fun q => (zy t q).elim⟩
  obtain ⟨b,be⟩ := h.2.1.2.1 e
  obtain ⟨c,fc⟩ := h.1.1 f
  obtain ⟨i,ci⟩ := rot.1.left c
  obtain ⟨x,px⟩ := h.1.1 p
  obtain ⟨y,xy⟩ := rot.1.left x
  have ne : ¬ Origin Q e := fun z => z e loop
  have of' : Same Q e o f := fun t et =>
    ⟨fun q => (zero t q).elim,fun q => (hs_perp_line rot fe (rw_align et) q).elim⟩
  have ep := (slide.toParallel.compare ne oe fp).mp of'
  have ax := hs_pair_same sym (rb_shift_back h) k px ep
  have cx := hs_pair_same sym (rb_shift_back h) fc px (slide.along fp)
  have iy := hs_turn_same rot.1 fe ci xy cx
  have ib := early_conj_motion sym loop zero rot fe slide oe run h fc fe ci be
  have silent := oc_quiet sym h px (fun t dt => hs_perp_line rot pd (rw_align dt))
  exact ⟨b,x,y,early_adjoint sym loop run h k be,xy,ax,
    fun t et => (ib t).symm.trans (iy t et),
    fun t dt => ⟨fun q => (silent t dt q).elim,fun q => (zero t q).elim⟩⟩

/-- Return through the perpendicular motion after changing the
    transverse coordinate. The other reading is preserved. -/
theorem early_conj_along (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : Slide Q f M) (xu : R x u) (yv : R y v) (uv : M u v) :
    Same Q e x y := by
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nz : ¬ Origin Q n := fun z => (rot.1.origin fe).mp ((rot.1.origin nf).mp z) e loop
  obtain ⟨_,_,q,h⟩ := (contact_reach sym loop run en).resolve_left nz
  exact rsl_read sym (rb_shift_back q) h (hs_turn_same rot.1.flip nf xu yv (m.along uv))

#print axioms early_conj_point
#print axioms early_conj_along
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
