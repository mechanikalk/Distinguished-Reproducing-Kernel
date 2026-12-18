import RHEarlyCriterion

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

/-- A local reading diagram. The first axis gives a, its reading at
    the common contact d gives b on the other axis. Crossing b with
    the unit gives c. Read c back at d on the first axis to get u.
    The two final readings of z are then prescribed. -/
def LocalAnchor (Q : X → X → Prop) (e f d x z : X) :=
  Contact.Agree Q f x z ∧
    ∃ a b c u, Contact.A Q e a ∧ Contact.Agree Q e x a ∧
      Contact.A Q f b ∧ Contact.Agree Q d a b ∧
      Q c e ∧ Contact.Agree Q f b c ∧
      Contact.A Q e u ∧ Contact.Agree Q d u c ∧ Contact.Agree Q e z u

/-- The second axis also has its rows distinguished by any one
    direction meeting its mark. Pull the readings onto the first axis. -/
theorem local_other_line (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (df : Q d f) (fx : Contact.A Q f x) (fy : Contact.A Q f y)
    (same : Contact.Agree Q d x y) : SameRow Q x y := by
  obtain ⟨p,dp⟩ := rot.1.left d
  obtain ⟨u,xu⟩ := rot.1.left x
  obtain ⟨v,yv⟩ := rot.1.left y
  have uv := early_conj_line sym loop run ((rot.1.edge fe dp).mp (sym _ _ df))
    ((ir_aligned rot.1 fe xu).mp (frame_direction.mp fx))
    ((ir_aligned rot.1 fe yv).mp (frame_direction.mp fy))
    (hs_turn_same rot.1 dp xu yv ((frame_directional sym).mp same))
  exact (ir_push_row rot.1 xu yv).mpr uv

/-- Each corner lies in the same row. The local diagram is independent
    of that row's name, even before a forward change is available. -/
theorem local_corner (sym : ∀ x y, Q x y → Q y x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (de : Q d e) (df : Q d f) (pe : Q p e) (pf : Q p f) :
    SameRow Q d p :=
  both d p ((frame_directional sym).mpr (rb_shift_meet sym de pe))
    ((frame_directional sym).mpr (rb_shift_meet sym df pf))

theorem local_rename (dp : SameRow Q d p) (h : LocalAnchor Q e f d x z) :
    LocalAnchor Q e f p x z := by
  obtain ⟨fx,a,b,c,u,ea,xa,fb,ab,ce,bc,eu,uc,zu⟩ := h
  have incl : ∀ t, Contact.A Q p t → Contact.A Q d t := fun _ pt =>
    frame_direction.mpr (total_aligned_flip
      (am_along (total_aligned_flip (frame_direction.mp pt)) (am_rev dp)))
  exact ⟨fx,a,b,c,u,ea,xa,fb,fun t pt => ab t (incl t pt),ce,bc,eu,
    fun t pt => uc t (incl t pt),zu⟩

/-- Gluing is forced. Compare the two diagrams successively at
    the first axis, second axis, crossing, first axis and output. -/
theorem local_unique (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (de : Q d e) (df : Q d f) (l : LocalAnchor Q e f d x y)
    (r : LocalAnchor Q e f d x z) : SameRow Q y z := by
  obtain ⟨xy,a,b,c,u,ea,xa,fb,ab,ce,bc,eu,uc,yu⟩ := l
  obtain ⟨xz,i,j,k,v,ei,xi,fj,ij,ke,jk,ev,vk,zv⟩ := r
  have ai := early_conj_line sym loop run loop (frame_direction.mp ea) (frame_direction.mp ei)
    ((frame_directional sym).mp (fun t et => (xa t et).symm.trans (xi t et)))
  have bj := local_other_line sym loop rot fe run df fb fj
    (fun t dt => (ab t dt).symm.trans ((ai t).trans (ij t dt)))
  have ck := both c k ((frame_directional sym).mpr (rb_shift_meet sym ce ke))
    (fun t ft => (bc t ft).symm.trans ((bj t).trans (jk t ft)))
  have uv := early_conj_line sym loop run (sym _ _ de) (frame_direction.mp eu) (frame_direction.mp ev)
    ((frame_directional sym).mp (fun t dt => (uc t dt).trans ((ck t).trans (vk t dt).symm)))
  exact both y z (fun t et => (yu t et).trans ((uv t).trans (zv t et).symm))
    (fun t ft => (xy t ft).symm.trans (xz t ft))

/-- Each common contact itself completes the transverse mark's
    diagram. The two initial projections are blank. -/
theorem local_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (de : Q d e) (df : Q d f) : LocalAnchor Q e f d f d := by
  have ff := (rot.1.edge fe fe).mpr loop
  exact ⟨(frame_directional sym).mpr (rb_shift_meet sym ff df),o,o,e,e,
    .inr (fun ⟨t,_,ot⟩ => zero t ot),
    fun t et => ⟨fun h => (hs_perp_line rot fe (frame_direction.mp et) h).elim,
      fun h => (zero t h).elim⟩,
    .inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ _ => Iff.rfl,loop,
    fun t ft => ⟨fun h => (zero t h).elim,fun h =>
      (rot.2 f e fe t (total_aligned_flip (frame_direction.mp ft)) (sym _ _ h)).elim⟩,
    .inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl,
    (frame_directional sym).mpr (rb_shift_meet sym de loop)⟩

#print axioms LocalAnchor
#print axioms local_other_line
#print axioms local_corner
#print axioms local_rename
#print axioms local_unique
#print axioms local_hit

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
