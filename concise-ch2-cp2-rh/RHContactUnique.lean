import RHContactDirections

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


/-- Compare a forward change with a reversible one by following
    the latter backwards. Only the blank and the two hits need
    to be identified in advance. -/
theorem contact_compare (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (m : ContactForward Q f M) (oe : M o e) (n : Slide Q f N) (ne : N o e)
    (mx : M x u) (nx : N x v) : SameRow Q u v := by
  obtain ⟨a,au⟩ := n.toParallel.onto u
  have rev := parallel_reverse n.toParallel
  have back : ∀ {x y}, N y x → Same Q f x y :=
    fun h t ft => (n.along h t ft).symm
  have xa := contact_cancel sym loop zero rot fe run cover turn
    m.1 rev.total m.2.1 (fun nk h g => (rev.compare nk h g).mp) m.2.2 back oe ne mx au
  exact pmx_row sym (pmx_of n.toParallel) au nx (am_rev xa)

/-- Before addition is available, two admissible forward changes
    already agree on every output row. -/
theorem contact_unique (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (n : ContactForward Q f N) (fz : N f z) (ze : Q z e)
    (mx : M x u) (nx : N x v) : SameRow Q u v := by
  obtain ⟨i,oi⟩ := m.1 o
  obtain ⟨j,oj⟩ := n.1 o
  have me : ∃ r, M o r ∧ SameRow Q r e :=
    ⟨i,oi,contact_land sym loop zero rot fe both m fy ye oi⟩
  have ne : ∃ r, N o r ∧ SameRow Q r e :=
    ⟨j,oj,contact_land sym loop zero rot fe both n fz ze oj⟩
  have slide := contact_reverse sym loop zero rot fe run cover turn (contact_saturate n) ne
  exact contact_compare sym loop zero rot fe run cover turn (contact_saturate m) me
    slide ⟨e,ne,am_refl⟩ ⟨u,mx,am_refl⟩ ⟨v,⟨v,nx,am_refl⟩,am_refl⟩

/-- Build the chart directly from the restored frame, before
    constructing either cubic table. -/
theorem contact_chart (h : DirectionTests Q e) : rw_at Q e := by
  obtain ⟨o,f,R,N,frame⟩ := contact_frame h
  obtain ⟨M,P,raw⟩ := hs_frame_restore frame
  have edge := ce_literal.mpr ⟨e,o,f,M,ce_iff.mpr ⟨P,raw⟩⟩
  obtain ⟨_,_,_,_,_,_,w⟩ := rw_literal.mp (ce_rows.mp edge)
  obtain ⟨_,zero,level,rot,fe,slide,oe,_⟩ := frame.1
  exact (hs_slide_level w rot fe zero slide oe).mpr level

/-- The canonical action is adding the unit. This identifies every
    allowed change, including those using a different perpendicular
    transport or different names of the output rows. -/
theorem contact_translate (h : DirectionTests Q e)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e) (x u : X) :
    (∃ v, M x v ∧ SameRow Q v u) ↔ IntrinsicSum Q e x u := by
  have loop := h.2.1
  obtain ⟨o,_,_,_,_,w⟩ := contact_chart h
  have g := an_group w
  have probe := g.reversible.toProbeSum
  have zero := ra_origin w
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have eo : Same Q f e o := fun t ft =>
    ⟨fun q => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (w.1 _ _ q)).elim,
      fun q => (zero t q).elim⟩
  have add : ContactForward Q f (IntrinsicSum Q e) :=
    ⟨probe.total e,fun nk a b sm => probe.compatible nk (fun _ _ => Iff.rfl) sm a b,
      fun {_ _} a => probe.compatible nf (fun t ft => (eo t ft).symm)
        (fun _ _ => Iff.rfl) (probe.zero zero _).1 a⟩
  obtain ⟨c,ec⟩ := probe.total e f
  have ce := ((contact_corner w.1 loop zero rot fe probe ec).1 e (.inl rfl)).mpr loop
  have same {v z} (mv : M x v) (ez : IntrinsicSum Q e x z) :=
    contact_unique w.1 loop zero rot fe h.2.2.1 (hs_frame_cover w rot fe)
      (fun a _ => rs_turns w zero a) (contact_joint w loop rot fe) m fy ye add ec ce mv ez
  constructor
  · rintro ⟨v,mv,vu⟩
    obtain ⟨z,ez⟩ := probe.total e x
    exact (ag_rows w am_refl am_refl (am_trans (am_rev (same mv ez)) vu)).mp ez
  intro eu
  obtain ⟨v,mv⟩ := m.1 x
  exact ⟨v,mv,same mv eu⟩

#print axioms contact_compare
#print axioms contact_unique
#print axioms contact_chart
#print axioms contact_translate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
