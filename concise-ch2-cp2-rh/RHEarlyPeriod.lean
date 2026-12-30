import RHEarlyAddRoots
import RHEarlyConjPeriod
import RHRepeatGrowth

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


/-- The nontrivial interchange is exactly the exclusion of a
    self-cancelling unit. This test also covers characteristic two. -/
theorem early_interchange (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    (∃ x H G, ¬ SameRow Q e x ∧ sc_pair Q H G ∧ H e x ∧ H x e) ↔
    ¬ AxisSum Q f o e e o := by
  constructor
  · rintro ⟨x,_,_,ne,p,ex,xe⟩ ee
    have ex' := (p.1.2.2 ex e).mp am_unit
    have one := am_of (o := o) (sc_refl Q) (x := e) (e := e) rfl rfl
    have canc := (axis_two_roots sym loop zero rot fe run cover both slide oe
      am_unit ex' one (am_of p ex xe)).resolve_left ne
    exact ne (axis_sum_cancel_left sym loop zero rot fe run cover both ee canc am_refl)
  intro two
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  have en : AxisSum Q f o e n o := ⟨_,slide,oe,no⟩
  have ne : AxisSum Q f o n e o := ⟨_,axis_slide_back slide,no,oe⟩
  have diff : ¬ SameRow Q e n := fun h => two (axis_sum_move sym en am_refl (am_rev h) am_refl)
  have live : ¬ Origin Q n := by
    intro z
    have no' : SameRow Q n o := fun t => ⟨fun h => (z t h).elim,fun h => (zero t h).elim⟩
    exact zero e ((pmx_row sym (pmx_of slide.toParallel) no oe no' e).mpr loop)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (axis_sum_axis zero cover ne)).resolve_left live
  obtain ⟨u,nu⟩ := p.1.1 n
  obtain ⟨r,orr⟩ := p.1.1 o
  have zr := (sc_origin p orr).mp zero
  have ro : SameRow Q r o := fun t => ⟨fun q => (zr t q).elim,fun q => (zero t q).elim⟩
  have ue := axis_sum_cancel_left sym loop zero rot fe run cover both
    (axis_sum_pair sym zero p en h nu orr) ne ro
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact ⟨n,_,_,diff,q,sat _ _ _ h am_refl,sat _ _ _ nu ue⟩

/-- A new row at the first stage is necessary and sufficient for
    strict growth at every stage. No constructed model is involved. -/
theorem early_growth (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    (¬ AxisSum Q f o e e o) ↔ ∀ k : Nat,
      (∀ x, UnitStage Q e k x → UnitStage Q e (Nat.succ k) x) ∧
      ∃ x, Aligned Q e x ∧ ¬ Origin Q x ∧ UnitStage Q e (Nat.succ k) x ∧
        ∀ y, UnitStage Q e k y → ¬ SameRow Q x y := by
  have eq := early_interchange sym loop zero rot fe run cover both slide oe
  have off : ¬ ∀ y, Contact.A Q e y :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  refine ⟨fun h => repeat_growth sym loop off run (eq.mpr h),?_⟩
  intro growth
  obtain ⟨x,_,_,⟨_,_,a,p,ex,xa,ea⟩,fresh⟩ := (growth 0).2
  obtain ⟨_,q,sat⟩ := ge_saturate p
  exact eq.mp ⟨x,_,_,fun row => fresh e am_refl (am_rev row),q,
    sat _ _ _ ex am_refl,sat _ _ _ xa (am_rev ea)⟩

/-- The period at the mark is exactly four precisely when the
    first growth test succeeds. Returning after two would identify
    the mark with its additive inverse. -/
theorem early_period (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ed : R e d) (da : R d a) (ab : R a b) (bc : R b c) :
    SameRow Q e c ∧ ¬ SameRow Q e d ∧ ¬ SameRow Q e b ∧
    (¬ SameRow Q e a ↔ ¬ AxisSum Q f o e e o) := by
  have ec := early_four_turns sym loop zero rot fe slide oe run cover both ed da ab bc
  have ed' : ¬ SameRow Q e d := fun h => rot.2 e d ed e am_unit (sym _ _ ((h e).mp loop))
  have eb : ¬ SameRow Q e b := fun h =>
    rot.2 b c bc b am_unit ((h c).mp (sym _ _ ((ec e).mp loop)))
  obtain ⟨n,nf⟩ := rot.1.right f
  have na := early_square_mark sym loop zero rot fe slide oe run cover nf ed da
  obtain ⟨l,lo⟩ := slide.toParallel.onto o
  have la := am_trans (am_rev (hs_slide_preimage sym rot fe zero slide oe lo nf)) na
  have ea : AxisSum Q f o e a o := axis_sum_move sym ⟨_,slide,oe,lo⟩ am_refl la am_refl
  exact ⟨ec,ed',eb,fun diff ee => diff (axis_sum_cancel_left sym loop zero rot fe run cover both
    ee ea am_refl),fun two h => two (axis_sum_move sym ea am_refl (am_rev h) am_refl)⟩

#print axioms early_interchange
#print axioms early_growth
#print axioms early_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
