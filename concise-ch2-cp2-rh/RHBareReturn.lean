import RHBareRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- Either input presentation preserves the distinction of names
    on the unit axis. -/
theorem bare_change (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (side : Equivalent Q R ∨ Equivalent (po_flip Q o) R) :
    DistinctAxis R e := by
  intro x y r m
  rcases side with d|d
  · exact (po_pin_eq d).mp pin r m
  have p := (an_map w).1
  have fd : DistinctAxis (po_flip Q o) e :=
    fun {_ _} a b => pin ((mi_ray w.1 p).mp a) ((mi_rows w.1 p).mp b)
  exact (po_pin_eq d).mp fd r m

/-- A change of input presentation returns the entire geometric
    action. The historical datum is recovered on the new input. -/
theorem bare_preserve (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (side : Equivalent Q R ∨ Equivalent (po_flip Q o) R) :
    Concise.ContactInput.datum R ∧ (∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ ContactArea (ContactLevel R) x y p z) := by
  have names : DistinctAxis R e := fun {_ _} r m => bare_change w pin side r m
  obtain ⟨⟨_,v⟩,pair,shift,mul⟩ := bare_transfer w side
  refine ⟨op_prior.mp (rw_comparison.mpr ⟨e,⟨o,f,_,D,P,v⟩,names⟩),?_⟩
  intro x y p z
  obtain ⟨r,c,xr,rc⟩ := (bare_formula w).2.2.1 x y
  exact ((bare_formula w).2.2.2 x y r c xr rc p z).trans
    ((mul c p z).trans
      ((bare_formula v).2.2.2 x y r c (pair _ _ _ xr) (shift _ _ rc) p z).symm)

/-- Both contacts read from the action reproduce it. All names
    remain unchanged in the four slots, including the output. -/
theorem bare_return (h : Concise.ContactInput.datum Q) :
    let A (x y : X) := ∀ p q z, ContactArea (ContactLevel Q) x y p z ↔ ContactArea (ContactLevel Q) x y q z
    let B (x y : X) := ∃ b n, Origin A b ∧ IntrinsicSum A y n b ∧ A x n
    ¬ Equivalent A B ∧ (Equivalent Q A ∨ Equivalent Q B) ∧
    ∀ R : X → X → Prop, (Equivalent R A ∨ Equivalent R B) →
      Concise.ContactInput.datum R ∧ (∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ ContactArea (ContactLevel R) x y p z) := by
  intro A B
  obtain ⟨e,⟨o,f,M,D,P,w⟩,pin⟩ := rw_comparison.mp (op_prior.mpr h)
  obtain ⟨cases,off,live⟩ := bare_readback w
  refine ⟨fun eq => off ((eq e e).mpr live),cases.imp And.left And.left,?_⟩
  intro R side
  apply bare_preserve w pin
  rcases cases with ⟨a,b⟩|⟨b,a⟩
  · exact side.imp (fun r x y => (a x y).trans (r x y).symm)
      (fun r x y => (b x y).trans (r x y).symm)
  exact side.symm.imp (fun r x y => (b x y).trans (r x y).symm)
    (fun r x y => (a x y).trans (r x y).symm)

#print axioms bare_change
#print axioms bare_preserve
#print axioms bare_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
