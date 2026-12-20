import ThermalSingleCriterion
import ThermalObservedExtrema

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The shell carrying a single blank is determined up to row
    agreement even when the collection was never iterated. -/
theorem thermal_single_unique (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    {E' : X → Prop} (one : SingleBlank Q e o L E' q) (other : SingleBlank Q e o L E' t) :
    SameRow Q q t := by
  obtain ⟨_,_,_,_,_,left,top,pm,mp,_⟩ := thermal_single_read w ee kc lp two one
  obtain ⟨_,_,_,_,_,right,high,_,nv,_⟩ := thermal_single_read w ee kc lp two other
  have mn := thermal_peak_agreement w (fun _ => Iff.rfl) top high
  exact (thermal_cell_order w left right).2.mp
    ((am_cancel w pm.2 mp (am_move w nv (am_rev mn) am_refl am_refl)).mpr am_refl)

/-- For any subcollection of possible reports the singleton at
    this quadrance survives exactly when it keeps a row touching u.
    Equivalently, it keeps some representative of d. -/
theorem thermal_single_restrict (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    {W' : X → Prop} (one : SingleBlank Q e o L W' t)
    (blank : BlankOn Q e o L W' t u)
    (touch : ∀ a, W' a → (Q a u ↔ SameRow Q a d)) :
    ∀ V' : X → Prop, (∀ a, V' a → W' a) →
      (SingleBlank Q e o L V' t ↔ ∃ a, V' a ∧ SameRow Q a d) ∧
      ((∃ a, V' a ∧ SameRow Q a d) → ∀ q, SingleBlank Q e o L V' q ↔ SameRow Q q t) := by
  intro V' sub
  have test := (thermal_contact_cell w ee kc lp).2
  have equiv : SingleBlank Q e o L V' t ↔ ∃ a, V' a ∧ SameRow Q a d := by
    obtain ⟨z,_,only⟩ := one
    have same : ∀ b, BlankOn Q e o L V' t b → SameRow Q b u := by
      rintro b ⟨read,a,va,ab⟩
      exact am_trans (only b ⟨read,a,sub a va,ab⟩) (am_rev (only u blank))
    constructor
    · rintro ⟨b,hb,_⟩
      have bu := same _ hb
      obtain ⟨_,a,va,ab⟩ := hb
      have ba := w.1 _ _ ((test a b).1.mp ab)
      exact ⟨a,va,(touch _ (sub a va)).mp (w.1 _ _ ((bu a).mp ba))⟩
    rintro ⟨a,va,ad⟩
    exact ⟨u,⟨blank.1,a,va,(test a u).1.mpr ((touch _ (sub a va)).mpr ad)⟩,same⟩
  refine ⟨equiv,?_⟩
  intro kept q
  have target := equiv.mpr kept
  refine ⟨fun other => thermal_single_unique w ee kc lp two other target,?_⟩
  intro eq
  obtain ⟨x,m,p,h,b,shell,_,_,_,_,_⟩ := thermal_single_read w ee kc lp two target
  obtain ⟨ep,np,j,bj,tj⟩ := (thermal_cell_iff w).mp shell
  have trial : RadialCell Q e o b q p := (thermal_cell_iff w).mpr
    ⟨ep,np,j,bj,(ag_rows w eq am_refl am_refl).mpr tj⟩
  exact (thermal_single_peak_iff w ee kc lp two V' trial).mpr
    ((thermal_single_peak_iff w ee kc lp two V' shell).mp target)

#print axioms thermal_single_unique
#print axioms thermal_single_restrict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
