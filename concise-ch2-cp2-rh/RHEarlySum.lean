import RHEarlyCrossComm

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

/-- Read a sum using a pair of slides in the two marked directions.
    The same composite takes the blank to x and y to its output. -/
def CrossSum (Q : X → X → Prop) (e f o x y z : X) : Prop :=
  ∃ A B, Slide Q f A ∧ Slide Q e B ∧ Chain A B o x ∧ Chain A B y z

theorem early_sum_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) (x y : X) :
    ∃ z, CrossSum Q e f o x y z := by
  obtain ⟨A,B,a,b,ox⟩ := early_cross_total sym loop zero rot fe run cover both slide oe x
  obtain ⟨z,yz⟩ := (chain_parallel a.toParallel b.toParallel).total y
  exact ⟨z,A,B,a,b,ox,yz⟩

theorem early_sum_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (xy : CrossSum Q e f o x y z) (yx : CrossSum Q e f o y x u) :
    SameRow Q z u := by
  obtain ⟨_,_,a,b,ox,yz⟩ := xy
  obtain ⟨_,_,m,n,oy,xu⟩ := yx
  exact early_cross_comm sym loop zero rot fe run cover both slide oe m n a b oy yz ox xu

theorem early_sum_single (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (xy : CrossSum Q e f o x y z) (xy' : CrossSum Q e f o x y u) :
    SameRow Q z u := by
  obtain ⟨_,yx⟩ := early_sum_total sym loop zero rot fe run cover both slide oe y x
  exact am_trans (early_sum_comm sym loop zero rot fe run cover both slide oe xy yx)
    (am_rev (early_sum_comm sym loop zero rot fe run cover both slide oe xy' yx))

/-- At any fixed first point a single composite works for all
    second points. This proves preservation and reflection of every
    live directional reading. -/
theorem early_sum_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (nk : ¬ Origin Q k) (xy : CrossSum Q e f o x y z) (xu : CrossSum Q e f o x u v) :
    Same Q k y u ↔ Same Q k z v := by
  obtain ⟨A,B,a,b,ox,yz⟩ := xy
  have c := chain_parallel a.toParallel b.toParallel
  obtain ⟨w,uw⟩ := c.total u
  have wv := early_sum_single sym loop zero rot fe run cover both slide oe ⟨A,B,a,b,ox,uw⟩ xu
  exact (c.compare nk yz uw).trans
    ⟨fun h t kt => (h t kt).trans (wv t),fun h t kt => (h t kt).trans (wv t).symm⟩

/-- Every blank name is a two-sided neutral input. -/
theorem early_sum_zero (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (blank : Origin Q a) (x : X) : CrossSum Q e f o a x x ∧ CrossSum Q e f o x a x := by
  have oa : SameRow Q o a := fun t =>
    ⟨fun h => (zero t h).elim,fun h => (blank t h).elim⟩
  obtain ⟨A,m,oa',xx⟩ := axis_sum_move sym (axis_sum_left o f x) oa am_refl am_refl
  have id : Slide Q e Eq := by
    refine ⟨⟨fun y => ⟨y,rfl⟩,fun y => ⟨y,rfl⟩,?_⟩,?_⟩
    · rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl
    rintro _ _ rfl _ _
    exact Iff.rfl
  refine ⟨⟨A,Eq,m,id,⟨a,oa',rfl⟩,x,xx,rfl⟩,?_⟩
  obtain ⟨M,N,p,q,i,oi,ix⟩ := early_cross_total sym loop zero rot fe run cover both slide oe x
  obtain ⟨j,aj⟩ := p.toParallel.total a
  obtain ⟨y,jy⟩ := q.toParallel.total j
  have ij := pmx_row sym (pmx_of p.toParallel) oi aj oa
  have xy := pmx_row sym (pmx_of q.toParallel) ix jy ij
  exact ⟨M,_,p,axis_slide_sat q,⟨i,oi,x,ix,am_refl⟩,j,aj,y,jy,am_rev xy⟩

#print axioms CrossSum
#print axioms early_sum_total
#print axioms early_sum_comm
#print axioms early_sum_single
#print axioms early_sum_read
#print axioms early_sum_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
