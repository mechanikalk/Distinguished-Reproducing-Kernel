import RHLiftTravel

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


/-- The preimage of k sees f. It is silent in the entire direction
    of k because every relevant test is reached by a paired change. -/
theorem lift_partner (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (ke : Q k e) :
    ∃ u, Q u f ∧ sx_quiet Q k u := by
  obtain ⟨u,uk⟩ := rot.1.right k
  refine ⟨u,(rot.1.edge uk fe).mpr ke,?_⟩
  intro t kt ut
  obtain ⟨_,_,p,h⟩ := early_line_motion sym loop zero rot fe run cover ke (rw_align kt)
    (fun z => z u (sym _ _ ut))
  obtain ⟨j,ju⟩ := p.2.1.2.1 u
  have jk := (sc_swap sym p).2.2 ju h |>.mpr ut
  exact rot.2 u k uk j (total_aligned_flip ((p.2.1.2.2 ju u).mpr am_unit)) jk

/-- Match any transverse reading by a row silent at k. No reading
    of the pair (k,y) is necessary to do this. -/
theorem lift_silent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (project : ∀ x, ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a) (ke : Q k e) (y : X) :
    ∃ r, Same Q f r y ∧ Same Q k r o := by
  obtain ⟨b,fb,yb⟩ := lift_at_other sym rot fe project y
  have by' := (frame_directional sym).mp yb
  rcases lift_other sym loop run rot fe fb with z|⟨_,_,p,h⟩
  · exact ⟨o,fun t ft => ⟨fun q => (zero t q).elim,fun q => (z t ((by' t ft).mp q)).elim⟩,
      fun _ _ => Iff.rfl⟩
  obtain ⟨u,uf,quiet⟩ := lift_partner sym loop run rot fe zero cover ke
  obtain ⟨r,ur⟩ := p.1.1 u
  have rb := hs_pair_same sym (rb_shift_back p) ur h
    (rb_shift_meet sym uf ((rot.1.edge fe fe).mpr loop))
  have miss := oc_quiet sym p ur quiet
  exact ⟨r,fun t ft => (rb t ft).trans (by' t ft).symm,
    fun t kt => ⟨fun h => (miss t kt h).elim,fun h => (zero t h).elim⟩⟩

/-- Move a silent row onto the requested row by changing its first
    reading. The blank moves along the unit axis. Their agreement at
    k survives, supplying the requested representative on that axis. -/
theorem lift_proxy (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    ∀ k, Q k e → ∀ y, ∃ a, Aligned Q e a ∧ Same Q k y a := by
  obtain ⟨o,zero,oe⟩ := lift_blank sym loop run rot fe eq
  have cover := lift_cover sym loop run rot fe eq
  have travel := lift_travel sym loop run rot fe zero cover (lift_step sym eq) oe
  have project := lift_at_mark eq
  intro k ke y
  obtain ⟨r,ry,ro⟩ := lift_silent sym loop run rot fe zero cover project ke y
  obtain ⟨a,ea,ra⟩ := project r
  obtain ⟨b,eb,yb⟩ := project y
  obtain ⟨_,move,ab⟩ := travel a b (frame_direction.mp ea) (frame_direction.mp eb)
  obtain ⟨u,ru⟩ := move.1 r
  obtain ⟨v,ov⟩ := move.1 o
  have ub := (frame_directional sym).mpr (move.2.1 (fun z => z e loop) ru ab
    ((frame_directional sym).mp ra))
  have same : Same Q f u y := fun t ft => (move.2.2 ru t ft).symm.trans (ry t ft)
  have row := lift_two_axes eq u y
    (fun t et => (ub t et).trans (yb t et).symm) ((frame_directional sym).mpr same)
  have ev := (cover v).resolve_left (fun ⟨t,ft,vt⟩ => zero t ((move.2.2 ov t ft).mpr vt))
  have uv := move.2.1 (fun z => z e ke) ru ov ro
  exact ⟨v,ev,fun t kt => (row t).symm.trans (uv t kt)⟩

#print axioms lift_partner
#print axioms lift_silent
#print axioms lift_proxy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
