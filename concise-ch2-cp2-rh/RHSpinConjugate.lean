import RHSpinMotion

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


/-- A genuine motion matches every cell in reverse order. The
    inverse partner of each change is derived by conjugation. -/
theorem spin_conjugate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (slide : Slide Q f T) (oe : T o e)
    (xu : R x u) (pq : R p q) : Contact.Match Q u q p x := by
  intro A B h i j ui pj
  have pair := repeat_paired.mp h
  obtain ⟨b,bq⟩ := pair.2.1.2.1 q
  obtain ⟨c,jc⟩ := rot.1.left j
  have row := early_conj_motion sym loop zero rot fe slide oe run pair pj pq jc bq
  exact (pair.2.2 ui bq).symm.trans ((rw_column sym row).symm.trans
    ((rot.1.edge xu jc).symm.trans ⟨sym _ _,sym _ _⟩))

/-- At p contacting f, agreement in the directions of e and p
    suffices. Carry the readings to the transverse direction and
    to a direction contacting e. No placement theorem is needed. -/
theorem spin_separate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (pf : Q p f) :
    Generation.Separates Q e p := by
  intro x y a b
  obtain ⟨u,xu⟩ := rot.1.left x
  obtain ⟨v,yv⟩ := rot.1.left y
  obtain ⟨c,pc⟩ := rot.1.left p
  obtain ⟨j,ej⟩ := rot.1.left e
  have live : ¬ Origin Q j := fun z => (rot.1.origin ej).mpr z e loop
  have miss : Same Q e j o := fun t et =>
    ⟨fun h => (rot.2 e j ej t (total_aligned_flip (rw_align et)) (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  obtain ⟨_,_,r',fj⟩ := local_transverse sym loop zero rot fe run cover live miss
  have same := rsl_read sym (rb_shift_back r') fj (hs_turn_same rot.1 ej xu yv a)
  exact (ir_push_row rot.1 xu yv).mpr
    (early_separate_f sym loop zero rot fe run cover slide oe ((rot.1.edge pc fe).mp pf)
      same (hs_turn_same rot.1 pc xu yv b))

/-- A normalized pair determines the actual image up to its row.
    The contact with e fixes the scale on the silent direction. -/
theorem spin_normal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (pf : Q p f)
    (qe : Q q e) (quiet : sx_quiet Q p q) (pc : R p c) : Contact.Row Q c q := by
  have first := rb_shift_meet sym ((rot.1.edge pc fe).mp pf) qe
  have other : Same Q p c q := fun t pt =>
    ⟨fun h => (rot.2 p c pc t (total_aligned_flip (rw_align pt)) (sym _ _ h)).elim,
      fun h => (quiet t pt h).elim⟩
  exact spin_separate sym loop zero rot fe run cover slide oe pf first other

/-- Every actual image passes the first test. -/
theorem spin_first (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (xu : R x u) :
    TurnAt Q f e x u := by
  refine ⟨fun t xt ut => rot.2 x u xu t (total_aligned_flip (rw_align xt)) (sym _ _ ut),
    fun miss => rr_quiet rot.1.flip fe xu miss,
    ?_⟩
  intro p q pf qe pq
  obtain ⟨c,pc⟩ := rot.1.left p
  have row := spin_normal sym loop zero rot fe run cover slide oe pf qe pq pc
  have m := spin_conjugate sym loop zero rot fe run slide oe xu pc
  exact fun A B h i j ui pj => (rw_column sym row).symm.trans (m A B h i j ui pj)

#print axioms spin_conjugate
#print axioms spin_separate
#print axioms spin_normal
#print axioms spin_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
