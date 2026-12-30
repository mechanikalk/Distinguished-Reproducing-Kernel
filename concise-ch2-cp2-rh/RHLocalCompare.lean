import RHLocalGlue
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

/-- The diagram at the blank has the unit as an output without
    requiring a specified common contact or any separation test. -/
theorem local_origin (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) : LocalAnchor Q e f d o e := by
  have oe : Contact.Agree Q f o e := fun t ft =>
    ⟨fun h => (zero t h).elim,fun h =>
      (rot.2 f e fe t (total_aligned_flip (frame_direction.mp ft)) (sym _ _ h)).elim⟩
  exact ⟨oe,o,o,e,e,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ _ => Iff.rfl,
    .inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ _ => Iff.rfl,loop,oe,
    .inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

/-- A live direction missing the first axis is a rescaling of f.
    Its preimage and the preimage of f both lie on the first axis.
    Move between them there and transport the move back. -/
theorem local_transverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (live : ¬ Origin Q k) (silent : Same Q e k o) :
    ∃ A B, sc_pair Q A B ∧ A f k := by
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨u,uk⟩ := rot.1.right k
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  have fu := rr_quiet rot.1.flip fe uk (fun t et kt => zero t ((silent t et).mp kt))
  have eu := (cover u).resolve_left (fun ⟨t,ft,ut⟩ => fu t ft ut)
  obtain ⟨_,_,q,qn⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨_,_,p,pu⟩ := (contact_reach sym loop run eu).resolve_left
    (fun z => live ((rot.1.origin uk).mp z))
  exact ⟨_,_,ir_pair rot.1 (sc_join (rb_shift_back q) p),n,u,nf,uk,e,qn,pu⟩

/-- To preserve every agreement, it suffices to compare each input
    with a first-axis representative, and only at a contact of e.
    At all remaining live directions the transverse reading suffices. -/
theorem local_axial (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (total : ∀ x, ∃ u, M x u) (along : ∀ {x u}, M x u → Same Q f x u)
    (test : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      M x u → M a v → Contact.Agree Q k u v) : ContactForward Q f M := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  refine ⟨total,?_,along⟩
  intro k x y u v nk xu yv xy
  rcases early_pair_split sym loop zero rot fe run cover k with silent|⟨_,_,i,p,ki,ie⟩
  · obtain ⟨_,_,q,fk⟩ := local_transverse sym loop zero rot fe run cover nk silent
    have ux := rsl_read sym q fk (along xu)
    have vy := rsl_read sym q fk (along yv)
    exact fun t kt => (ux t kt).symm.trans ((xy t kt).trans (vy t kt))
  have same := rsl_read sym p ki xy
  obtain ⟨a,ea,xa⟩ := local_proxy sym loop zero rot fe whole cover (.inl rfl) ie x
  obtain ⟨b,ab⟩ := total a
  have ya : Same Q i y a := fun t it => (same t it).symm.trans (xa t it)
  have ub := test i x a u b ie (frame_direction.mpr ea) ((frame_directional sym).mpr xa) xu ab
  have vb := test i y a v b ie (frame_direction.mpr ea) ((frame_directional sym).mpr ya) yv ab
  exact rsl_read sym (rb_shift_back p) ki ((frame_directional sym).mp
    (fun t it => (ub t it).trans (vb t it).symm))

/-- The local diagram automatically preserves its transverse entry.
    The remaining two tests concern only points and their readings. -/
theorem local_axial_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) :
    ContactForward Q f (LocalAnchor Q e f d) ↔
      (∀ x, ∃ u, LocalAnchor Q e f d x u) ∧
      (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
        LocalAnchor Q e f d x u → LocalAnchor Q e f d a v → Contact.Agree Q k u v) := by
  constructor
  · intro m
    refine ⟨m.1,?_⟩
    intro k x a u v ke _ xa xu av
    exact (frame_directional sym).mpr
      (m.2.1 (fun z => z e ke) xu av ((frame_directional sym).mp xa))
  rintro ⟨total,test⟩
  exact local_axial sym loop whole rot fe cover total
    (fun {_ _} h => (frame_directional sym).mp h.1) test

#print axioms local_origin
#print axioms local_transverse
#print axioms local_axial
#print axioms local_axial_iff

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
