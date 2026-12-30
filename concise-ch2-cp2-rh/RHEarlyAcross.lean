import RHEarlyCross
import RHEarlyRay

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

/-- A common transverse reading can be subtracted. The remaining
    points lie on the marked axis, where a single live test separates. -/
theorem early_separate_f (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (pe : Q p e) : Generation.Separates Q f p := by
  intro x y fx px
  obtain ⟨B,b,n,ob,xb⟩ := early_coordinate_other sym loop zero rot fe run cover slide oe x
  obtain ⟨u,ux⟩ := n.toParallel.onto x
  obtain ⟨v,vy⟩ := n.toParallel.onto y
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have np : ¬ Origin Q p := fun z => z e pe
  have uo := (n.toParallel.compare nf ux ob).mpr xb
  have vo := (n.toParallel.compare nf vy ob).mpr
    (fun t ft => (fx t ft).symm.trans (xb t ft))
  have eu := (cover u).resolve_left (fun ⟨t,ft,ut⟩ => zero t ((uo t ft).mp ut))
  have ev := (cover v).resolve_left (fun ⟨t,ft,vt⟩ => zero t ((vo t ft).mp vt))
  exact pmx_row sym (pmx_of n.toParallel) ux vy
    (early_conj_line sym loop run (sym _ _ pe) eu ev ((n.toParallel.compare np ux vy).mpr px))

/-- A point meeting the transverse mark separates together with
    the reference direction. Its preimage tests the predecessor of f,
    which lies on the reference line. -/
theorem early_separate_e (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (pf : Q p f) : Generation.Separates Q e p := by
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨a,ap⟩ := rot.1.right p
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have an := (rot.1.edge ap nf).mpr pf
  obtain ⟨_,_,q,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z a (sym _ _ an))
  obtain ⟨b,ba⟩ := q.2.1.2.1 a
  have pair := sc_swap sym q
  have be := (pair.2.2 ba h).mpr an
  intro x y ex px
  obtain ⟨u,ux⟩ := rot.1.right x
  obtain ⟨v,vy⟩ := rot.1.right y
  have uv := hs_turn_same rot.1.flip ap ux vy px
  exact (ir_push_row rot.1 ux vy).mp (early_separate_f sym loop zero rot fe run cover slide oe be
    (hs_turn_same rot.1.flip fe ux vy ex) (rsl_read sym (rb_shift_back pair) ba uv))

/-- One live diagonal allows two arbitrary readings to be crossed.
    Translate the first point back to the blank, find the second
    reading there, and return by the same translation. -/
theorem early_cross_perp (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o) : Generation.Crossing Q d c := by
  have run := ((raw_whole sym loop).mp whole).1
  have nc : ¬ Origin Q c := fun z => z e ce
  have nd : ¬ Origin Q d := fun z => nc ((rot.1.origin cd).mpr z)
  intro x y
  obtain ⟨A,B,m,n,ox⟩ := early_cross_total sym loop zero rot fe run cover both slide oe x
  have p := chain_parallel m.toParallel n.toParallel
  obtain ⟨u,uy⟩ := p.onto y
  obtain ⟨z,uz,oz⟩ := early_perp_read sym loop zero rot fe whole cover ce cd live u
  obtain ⟨v,zv⟩ := p.total z
  exact ⟨v,(p.compare nd ox zv).mp oz,
    (p.compare nc zv uy).mp (fun t ct => (uz t ct).symm)⟩

/-- The old four-direction criterion follows from the diagonal
    test at the single corner obtained by translating f by e. -/
theorem early_four (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (corner : T f c) (live : ¬ RawRead Q e c c o) : Four Q := by
  have run := ((raw_whole sym loop).mp whole).1
  have ne : ¬ Origin Q e := fun z => z e loop
  have nf : ¬ Origin Q f := fun z => ne ((rot.1.origin fe).mp z)
  have fo : Same Q e f o := fun t et =>
    ⟨fun q => (hs_perp_line rot fe (rw_align et) q).elim,fun q => (zero t q).elim⟩
  have ce := ((slide.toParallel.compare ne corner oe).mp fo e (.inl rfl)).mpr loop
  have cf := (slide.along corner f (.inl rfl)).mp ((rot.1.edge fe fe).mpr loop)
  obtain ⟨d,cd⟩ := rot.1.left c
  have de := (rot.1.edge cd fe).mp cf
  have pair : Generation.Separates Q f c := early_separate_f sym loop zero rot fe run cover slide oe ce
  have ed : Generation.Separates Q e d := by
    intro x y ex dx
    obtain ⟨u,ux⟩ := rot.1.right x
    obtain ⟨v,vy⟩ := rot.1.right y
    exact (ir_push_row rot.1 ux vy).mp (pair (hs_turn_same rot.1.flip fe ux vy ex)
      (hs_turn_same rot.1.flip cd ux vy dx))
  refine ⟨e,f,d,c,ne,nf,fun h => h e de,fun h => h e ce,?_,
    early_cross_perp sym loop zero rot fe whole cover both slide oe ce cd live,
    ed,early_separate_e sym loop zero rot fe run cover slide oe cf,early_separate_f sym loop zero rot fe run cover slide oe de,pair⟩
  intro x y
  obtain ⟨B,b,n,ob,yb⟩ := early_coordinate_other sym loop zero rot fe run cover slide oe y
  obtain ⟨A,a,m,oa,xa⟩ := early_coordinate sym loop zero rot fe run cover slide oe x
  obtain ⟨z,az⟩ := n.toParallel.total a
  have bz := (n.toParallel.compare nf ob az).mp (m.along oa)
  exact ⟨z,fun t et => (xa t et).trans (n.along az t et),
    fun t ft => (bz t ft).symm.trans (yb t ft).symm⟩

#print axioms early_separate_f
#print axioms early_separate_e
#print axioms early_cross_perp
#print axioms early_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
