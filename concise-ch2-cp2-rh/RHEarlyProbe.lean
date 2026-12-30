import RHEarlySum
import RHEarlyInverse
import RHContactCorner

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

/-- All contacts along a direction respect the constructed addition.
    The two inputs are compared by commuting the translations once. -/
theorem early_probe (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) : ProbeSum Q (CrossSum Q e f o) := by
  refine ⟨early_sum_total sym loop zero rot fe run cover both slide oe,
    fun blank => early_sum_zero sym loop zero rot fe run cover both slide oe blank,?_⟩
  intro k x u y v z w nk xu yv xy uv
  obtain ⟨c,uy⟩ := early_sum_total sym loop zero rot fe run cover both slide oe u y
  obtain ⟨d,yx⟩ := early_sum_total sym loop zero rot fe run cover both slide oe y x
  obtain ⟨a,yu⟩ := early_sum_total sym loop zero rot fe run cover both slide oe y u
  have zd := early_sum_comm sym loop zero rot fe run cover both slide oe xy yx
  have ac := early_sum_comm sym loop zero rot fe run cover both slide oe yu uy
  have da := (early_sum_read sym loop zero rot fe run cover both slide oe nk yx yu).mp xu
  have cw := (early_sum_read sym loop zero rot fe run cover both slide oe nk uy uv).mp yv
  exact fun t kt => (zd t).trans ((da t kt).trans ((ac t).trans (cw t kt)))

/-- Given the first argument, the second can be solved from any
    output, and agreement in each live direction is reflected. -/
theorem early_reversible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    Seed.Reversible Q (CrossSum Q e f o) := by
  refine ⟨early_probe sym loop zero rot fe run cover both slide oe,?_,
    fun nk xy xu => (early_sum_read sym loop zero rot fe run cover both slide oe nk xy xu).mpr⟩
  intro x z
  obtain ⟨A,B,a,b,ox⟩ := early_cross_total sym loop zero rot fe run cover both slide oe x
  obtain ⟨y,yz⟩ := (chain_parallel a.toParallel b.toParallel).onto z
  exact ⟨y,A,B,a,b,ox,yz⟩

/-- Every total compatible comparison has the same cancelling row
    for the unit, and the two corresponding evaluations are inverse
    in both orders. The cancelling entry follows from geometry. -/
theorem early_probe_inverse {W : X → X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (nf : R n f) (probe : ProbeSum Q W) :
    (∀ z, W e n z → Origin Q z) ∧
    (∀ x y z, W e x y → W y n z → SameRow Q x z) ∧
    (∀ x y z, W x n y → W e y z → SameRow Q x z) := by
  have blank : ∀ z, W e n z → Origin Q z :=
    fun _ => contact_opposite sym loop zero rot fe nf both run cover probe
  obtain ⟨z,en⟩ := probe.total e n
  exact ⟨blank,(early_inverse sym loop (blank z en) rot fe run cover both probe en).2.2⟩

/-- The constructed operation realizes both cancellations. -/
theorem early_sum_inverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) (nf : R n f) :
    let W := CrossSum Q e f o
    (∀ z, W e n z → Origin Q z) ∧
    (∀ x y z, W e x y → W y n z → SameRow Q x z) ∧
    (∀ x y z, W x n y → W e y z → SameRow Q x z) :=
  early_probe_inverse sym loop zero rot fe run cover both nf (early_probe sym loop zero rot fe run cover both slide oe)

#print axioms early_probe
#print axioms early_reversible
#print axioms early_probe_inverse
#print axioms early_sum_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
