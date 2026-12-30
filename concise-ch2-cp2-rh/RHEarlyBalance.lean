import RHEarlyNormalize
import RHEarlyNormalizePoint
import RHEarlySeparation
import RHEarlyConjRealize
import RHEarlyGroup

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


/-- On the contacts of the mark a nonzero diagonal is equivalent
    to two simultaneous observable distinctions. No placement. -/
theorem early_balance (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    (∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) ↔
      (∃ x y, ¬ Contact.Match Q x y y x) ∧ (∃ x H G, ¬ SameRow Q e x ∧ sc_pair Q H G ∧ H e x ∧ H x e) := by
  have run := ((raw_whole sym loop).mp whole).1
  have eq := early_no_norm sym loop zero rot fe slide oe whole cover both
  have step := early_interchange sym loop zero rot fe run cover both slide oe
  constructor
  · intro diag
    refine ⟨(early_grid sym loop zero rot fe slide oe whole cover diag).1,step.mpr ?_⟩
    intro ee
    exact eq.mp diag ⟨e,e,e,am_star_one,am_one_left,ee⟩
  rintro ⟨sep,move⟩
  apply eq.mpr
  rintro ⟨b,d,u,bd,mul,sum⟩
  exact early_norm_live sym loop zero rot fe run cover both slide oe
    ((early_distinction sym loop whole).mp sep) (step.mp move) bd mul sum zero

/-- Supply the earlier additive group (including its four-direction
    clause) from the diagonal test. Only one diagonal is used. -/
theorem early_group_of_diagonal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) : ag_laws Q o := by
  obtain ⟨c,fc⟩ := slide.toParallel.total f
  have ne : ¬ Origin Q e := fun z => z e loop
  have fo : Same Q e f o := fun t et =>
    ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
  have ce := ((slide.toParallel.compare ne fc oe).mp fo e (.inl rfl)).mpr loop
  exact early_group sym loop zero rot fe whole cover both slide oe fc (fun r => diag c o ce r zero)

/-- Every point contacting the reference lies on a line containing
    a self-contacting representative. The normalization is constructed
    from the transverse reading and a skew square root. -/
theorem early_unitize (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) (xe : Q x e) :
    ∃ H G c, sc_pair Q H G ∧ H c x ∧ Q c c := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  have sep := ((early_balance sym loop zero rot fe whole cover both slide oe).mp diag).1
  have phase := (early_distinction sym loop whole).mp sep
  obtain ⟨b,read⟩ := total f x
  obtain ⟨d,star,_,_⟩ := raw_involution sym loop run read.1
  have bd := (early_star_iff sym loop run zero off).mpr ⟨read.1,star⟩
  obtain ⟨u,mul⟩ := early_total sym loop run zero read.1 d
  obtain ⟨a,sum⟩ := axis_sum_total sym loop zero run slide oe am_unit u
  have r := early_contact_norm sym loop zero rot fe whole cover both xe read bd mul sum
  obtain ⟨j,k,jk,prod⟩ := axis_one_norm sym loop zero rot fe run cover both slide oe phase bd mul sum
  exact axis_normalize sym loop run zero off r (diag x a xe r) jk prod

#print axioms early_balance
#print axioms early_group_of_diagonal
#print axioms early_unitize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
