import RHEarlyConjMove
import RHEarlyAdd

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


/-- Two perpendicular changes commute with every paired scale.
    Passing through the first turn changes the scale to the inverse
    partner. Passing through the second restores it. -/
theorem early_conj_twice (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (h : sc_pair Q H G) (xy : R x y) (yz : R y z)
    (xu : H x u) (uv : R u v) (va : R v a) (zb : H z b) :
    SameRow Q a b := by
  obtain ⟨p,py⟩ := h.2.1.2.1 y
  obtain ⟨q,pq⟩ := rot.1.left p
  have vp := early_conj_motion sym loop zero rot fe slide oe run h xu xy uv py
  have qb := early_conj_motion sym loop zero rot fe slide oe run
    (rb_shift_back (sc_swap sym h)) py yz pq zb
  intro t
  obtain ⟨s,st⟩ := rot.1.right t
  exact (rot.1.edge va st).symm.trans ((vp s).trans ((rot.1.edge pq st).trans (qb t)))

/-- The scale sending e to its double turn also sends the incoming
    point n to e. Apply it to the reversed slide to obtain another
    unit slide. The two predecessors must have the same row. -/
theorem early_square_mark (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (nf : R n f) (ed : R e d) (da : R d a) : SameRow Q n a := by
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have zn : ¬ Origin Q n := fun z => (rot.1.origin fe).mp ((rot.1.origin nf).mp z) e loop
  obtain ⟨U,_,p,move⟩ := (contact_reach sym loop run en).resolve_left zn
  have pushed := ir_pair rot.1 p
  have df := (pushed.1.2.2 (show ir_push R U d f from ⟨e,n,ed,nf,move⟩) f).mpr am_unit
  have ea := (ir_aligned rot.1 fe da).mp df
  have za : ¬ Origin Q a := fun z => (rot.1.origin ed).mpr ((rot.1.origin da).mpr z) e loop
  obtain ⟨_,_,h,eh⟩ := (contact_reach sym loop run ea).resolve_left za
  obtain ⟨b,nb⟩ := h.1.1 n
  obtain ⟨u,bu⟩ := rot.1.left b
  obtain ⟨v,uv⟩ := rot.1.left u
  have va := early_conj_twice sym loop zero rot fe slide oe run h nf fe nb bu uv eh
  have be : SameRow Q b e := by
    intro t
    obtain ⟨i,ti⟩ := rot.1.left t
    obtain ⟨j,ij⟩ := rot.1.left i
    exact (rot.1.edge bu ti).trans ((rot.1.edge uv ij).trans
      ((va j).trans ((rot.1.edge da ij).symm.trans (rot.1.edge ed ti).symm)))
  obtain ⟨l,lo⟩ := slide.toParallel.onto o
  have nl := hs_slide_preimage sym rot fe zero slide oe lo nf
  have sum : AxisSum Q f o n e o :=
    axis_sum_move sym ⟨_,axis_slide_back slide,lo,oe⟩ (am_rev nl) am_refl am_refl
  obtain ⟨r,orr⟩ := h.1.1 o
  have zr := (sc_origin h orr).mp zero
  have ro : SameRow Q r o := fun t => ⟨fun k => (zr t k).elim,fun k => (zero t k).elim⟩
  obtain ⟨_,m,om,ao⟩ := axis_sum_move sym (axis_sum_pair sym zero h sum nb eh orr) be am_refl ro
  exact hs_slide_preimage sym rot fe zero m om ao nf

#print axioms early_conj_twice
#print axioms early_square_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
