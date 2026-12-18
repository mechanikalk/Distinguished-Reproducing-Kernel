import RHLocalFibre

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

/-- The quiet fibre transports to the other axis. A forward change
    fixing the blank fixes that entire axis by a single reading there. -/
theorem local_other_fixed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oo : M o o)
    (fx : Aligned Q f x) (xy : M x y) : SameRow Q x y := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨u,ux⟩ := rot.1.right x
  obtain ⟨v,vy⟩ := rot.1.right y
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  have eu := (p.1.2.2 h u).mpr (total_aligned_flip ((ir_aligned rot.1 nf ux).mpr fx))
  have live : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym live (fun t et => hs_perp_line rot fe (rw_align et))
  have fu := hs_axis_quiet sym rot fe zero (hs_closure_axes zero sym (repeat_closure sym loop run))
    off (total_aligned_flip eu)
  have ex := rr_quiet rot.1 fe ux fu
  have yo := m.2.1 (show ¬ Origin Q e from fun z => z e loop) xy oo
    (fun t et => ⟨fun q => (ex t et q).elim,fun q => (zero t q).elim⟩)
  have fv := rr_quiet rot.1.flip fe vy (fun t et yt => zero t ((yo t et).mp yt))
  have ev := (cover v).resolve_left (fun ⟨t,ft,vt⟩ => fv t ft vt)
  have nv := hs_turn_same rot.1.flip nf ux vy (m.2.2 xy)
  exact (ir_push_row rot.1 ux vy).mp (early_conj_line sym loop run loop
    (total_aligned_flip eu) ev (rsl_read sym (rb_shift_back p) h nv))

/-- The fixed transverse mark detects any movement along the
    first axis without assuming separation. -/
theorem local_axis_fixed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oo : M o o)
    (ex : Aligned Q e x) (live : ¬ Origin Q x) (xy : M x y) : SameRow Q x y := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨v,fv⟩ := m.1 f
  have row := local_other_fixed sym loop zero rot fe whole cover m oo am_unit fv
  obtain ⟨_,_,p,px⟩ := (contact_reach sym loop run ex).resolve_left live
  have fx : sx_quiet Q f x := oc_quiet sym p px (fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))
  have ey := (cover y).resolve_left
    (fun ⟨t,ft,yt⟩ => fx t ft ((m.2.2 xy t ft).mpr yt))
  have ax := total_aligned_flip ((p.1.2.2 px y).mp (total_aligned_flip ey))
  rcases rw_line.mpr ax with same|apart
  · exact same
  have along : Aligned Q f x := by
    apply rw_align
    right
    rintro ⟨t,ft,xt⟩
    have nt : ¬ Origin Q t := fun z => z x (sym _ _ xt)
    have test := m.2.1 nt fv xy (rb_shift_meet sym ft xt)
    exact apart ⟨t,xt,(test t (.inl rfl)).mp ((row t).mp ft)⟩
  exact (rot.2 f e fe e (total_aligned_flip ((p.1.2.2 px f).mpr along)) loop).elim

/-- For a live direction, compare a point to a representative on
    a fixed axis. This suffices even for a change acting only forward. -/
theorem local_rigid (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oo : M o o) (xy : M x y) : SameRow Q x y := by
  have run := ((raw_whole sym loop).mp whole).1
  intro t
  have test (nt : ¬ Origin Q t) : Q x t ↔ Q y t := by
    obtain ⟨a,ax,xa⟩ := local_represent sym loop zero rot fe whole cover nt x
    obtain ⟨b,ab⟩ := m.1 a
    have fixed : Q a t ↔ Q b t := by
      rcases ax with ea|fa
      · rcases contact_reach sym loop run ea with blank|⟨_,_,p,h⟩
        · have bo := m.2.1 nt ab oo (fun u _ =>
            ⟨fun q => (blank u q).elim,fun q => (zero u q).elim⟩)
          exact (Iff.intro (fun q => (blank t q).elim) (fun q => (zero t q).elim)).trans
            (bo t (.inl rfl)).symm
        have live : ¬ Origin Q a := fun z => (sc_origin p h).mpr z e loop
        exact local_axis_fixed sym loop zero rot fe whole cover m oo ea live ab t
      exact local_other_fixed sym loop zero rot fe whole cover m oo fa ab t
    exact (xa t (.inl rfl)).trans (fixed.trans ((m.2.1 nt xy ab xa) t (.inl rfl)).symm)
  exact ⟨fun q => (test (fun z => z x (sym _ _ q))).mp q,
    fun q => (test (fun z => z y (sym _ _ q))).mpr q⟩

#print axioms local_other_fixed
#print axioms local_axis_fixed
#print axioms local_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
