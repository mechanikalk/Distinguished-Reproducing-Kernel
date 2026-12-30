import RHContactForward
import RHReadingSmall

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q R M : X → X → Prop}
variable {e f t x y z : X}

/-- One contact in the marked direction supplies the entire reading.
    Carry the mark with the other member of the reproducing pair. -/
theorem reading_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (et : Contact.A Q e t) (xt : Q x t) :
    ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a := by
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp et)).resolve_left
    (fun blank => blank x (sym _ _ xt))
  obtain ⟨a,ea⟩ := p.2.1.1 e
  have at' := sym _ _ ((p.2.2 h ea).mp loop)
  exact ⟨a,frame_direction.mpr ((p.2.1.2.2 ea e).mp am_unit),
    (frame_directional sym).mpr (rsl_read sym (rb_shift_back p) h (rb_shift_meet sym xt at'))⟩

/-- A point missed by the transverse direction and a second,
    distinguishable point on the same contact of f must also be
    missed by the marked direction. -/
theorem reading_silent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (xf : Q x f) (diff : ¬ SameRow Q x f) (fz : sx_quiet Q f z) (xz : sx_quiet Q x z) :
    sx_quiet Q e z := by
  intro t et zt
  obtain ⟨a,ea,za⟩ := reading_hit sym loop run (frame_direction.mpr (rw_align et)) zt
  have fa : sx_quiet Q f a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with zero|⟨_,_,p,h⟩
    · exact fun u _ => zero u
    exact oc_quiet sym p h (fun u fu eu =>
      rot.2 f e fe u (total_aligned_flip (rw_align fu)) (sym _ _ eu))
  have along := am_along (frame_direction.mp ea) (am_rev (contact_both sym both za fz fa))
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run along).resolve_left (fun blank => blank t zt)
  have xe := oc_quiet sym (rb_shift_back p) h xz
  apply diff
  refine both x f ?_ ((frame_directional sym).mpr (rb_shift_meet sym xf ((rot.1.edge fe fe).mpr loop)))
  intro u eu
  have xu : sx_quiet Q x u := by
    rcases contact_reach sym loop run (frame_direction.mp eu) with zero|⟨_,_,q,k⟩
    · exact fun i _ => zero i
    exact oc_quiet sym q k xe
  exact ⟨fun h => (xu x (.inl rfl) (sym _ _ h)).elim,
    fun h => (hs_perp_line rot fe (frame_direction.mp eu) h).elim⟩

/-- The incoming point of the transverse mark gives a blank under
    the forward change. No projection, prior blank, cover or placement
    is needed to construct it. -/
theorem reading_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e) : ∃ o, Origin Q o := by
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨z,nz⟩ := m.1 n
  obtain ⟨x,xy⟩ := rot.1.right y
  have yf := (m.2.2 fy f (.inl rfl)).mp ((rot.1.edge fe fe).mpr loop)
  have xf := (rot.1.edge xy fe).mpr ye
  have xn := (rot.1.edge xy nf).mpr yf
  have diff : ¬ SameRow Q x f := fun h => rot.2 n f nf n am_unit (sym _ _ ((h n).mp xn))
  have fz : sx_quiet Q f z := fun t ft zt =>
    hs_perp_line rot nf (rw_align ft) ((m.2.2 nz t ft).mpr zt)
  have live : ¬ Origin Q x := fun b => b f xf
  have zy := m.2.1 live nz fy (rb_shift_meet sym (sym _ _ xn) (sym _ _ xf))
  have xz : sx_quiet Q x z := fun t xt zt =>
    rot.2 x y xy t (total_aligned_flip (rw_align xt)) (sym _ _ ((zy t xt).mp zt))
  have ez := reading_silent sym loop rot fe run both xf diff fz xz
  refine ⟨z,?_⟩
  intro t zt
  have bits := reading_bits sym loop rot fe run both ez fz zt
  exact reading_small sym loop rot fe xy ye yf bits
    (ez e (.inl rfl)) (fz f (.inl rfl)) (xz x (.inl rfl)) t zt

#print axioms reading_hit
#print axioms reading_silent
#print axioms reading_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
