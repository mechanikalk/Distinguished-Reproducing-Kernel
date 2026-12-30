import RHEarlyConjSquare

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


theorem early_turn_rows (rot : hs_perp_motion Q R) (xu : R x u) (yv : R y v)
    (xy : SameRow Q x y) : SameRow Q u v := by
  intro t
  obtain ⟨s,st⟩ := rot.1.right t
  exact (rot.1.edge xu st).symm.trans ((xy s).trans (rot.1.edge yv st))

/-- The orbit n, f, e, d, a closes because n and a are both
    predecessors of the unit slide. Two turns commute with every
    scale, so four turns fix the entire reference direction. -/
theorem early_four_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ex : Aligned Q e x) (xy : R x y) (yz : R y z) (zu : R z u) (uv : R u v) :
    SameRow Q x v := by
  rcases contact_reach sym loop run ex with zx|⟨_,_,h,k⟩
  · have zz := (rot.1.origin yz).mp ((rot.1.origin xy).mp zx)
    have zv := (rot.1.origin uv).mp ((rot.1.origin zu).mp zz)
    exact fun t => ⟨fun q => (zx t q).elim,fun q => (zv t q).elim⟩
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨d,ed⟩ := rot.1.left e
  obtain ⟨a,da⟩ := rot.1.left d
  have na := early_square_mark sym loop zero rot fe slide oe run cover nf ed da
  obtain ⟨b,nb⟩ := h.1.1 n
  obtain ⟨c,ac⟩ := h.1.1 a
  have zc := early_conj_twice sym loop zero rot fe slide oe run h ed da k xy yz ac
  have bz := am_trans (rw_pair_congr h nb ac na) (am_rev zc)
  obtain ⟨p,bp⟩ := rot.1.left b
  obtain ⟨q,pq⟩ := rot.1.left p
  have qx := early_conj_twice sym loop zero rot fe slide oe run h nf fe nb bp pq k
  exact am_trans (am_rev qx) (early_turn_rows rot pq uv (early_turn_rows rot bp zu bz))

theorem early_four_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xy : R x y) (yz : R y z) (zu : R z u) (uv : R u v) : Same Q e x v := by
  intro t et
  obtain ⟨i,ti⟩ := rot.1.left t
  obtain ⟨j,ij⟩ := rot.1.left i
  obtain ⟨k,jk⟩ := rot.1.left j
  obtain ⟨l,kl⟩ := rot.1.left k
  have tl := early_four_axis sym loop zero rot fe slide oe run cover (rw_align et) ti ij jk kl
  have first := (rot.1.edge xy ti).trans (rot.1.edge yz ij)
  have last := (rot.1.edge zu jk).trans (rot.1.edge uv kl)
  exact first.trans (last.trans (rw_column sym tl).symm)

/-- Four perpendicular turns restore every row, even before any
    diagonal or placement requirement is imposed. -/
theorem early_four_turns (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (xy : R x y) (yz : R y z) (zu : R z u) (uv : R u v) : SameRow Q x v := by
  obtain ⟨b,vb⟩ := rot.1.left v
  have first := early_four_read sym loop zero rot fe slide oe run cover xy yz zu uv
  have next := early_four_read sym loop zero rot fe slide oe run cover yz zu uv vb
  exact both x v ((frame_directional sym).mpr first)
    ((frame_directional sym).mpr (hs_turn_same rot.1.flip fe xy vb next))

#print axioms early_turn_rows
#print axioms early_four_axis
#print axioms early_four_read
#print axioms early_four_turns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
