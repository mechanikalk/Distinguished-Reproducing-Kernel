import SignedExactReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidencePlane (Origin Radial)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

/-- The new table can initially be different. One matched unit
    reading on the overlap fixes the scale. Even when the other
    outputs have several names, no old answer is lost. -/
theorem hs_exact_overlap {S : X → X → Prop}
    (test : S a b) (old : K a b e) (next : L a b e)
    (single : ∀ i, L a b i → SameRow Q e i)
    (agree : ∀ i j, S i j → ∀ z, hs_rescale Q e o c K i j z ↔ L i j z) :
    SameRow Q e c ∧ ∀ i j, S i j → ∀ z, K i j z → L i j z := by
  obtain ⟨_,_,hit⟩ := (agree a b test e).mpr next
  have ec := single c ((agree a b test c).mp ⟨e,old,hs_exact_factor hit⟩)
  exact ⟨ec,fun i j s z k => (agree i j s z).mp
    ((hs_exact_substitute ec).mp (hs_exact_retain k))⟩

/-- When the new answer is unambiguous and old answer names
    are saturated, forward retention gives the complete comparison. -/
theorem hs_exact_overlap_rows {S : X → X → Prop}
    (test : S a b) (old : K a b e) (next : L a b e)
    (total : ∀ i j, S i j → ∃ z, K i j z)
    (names : ∀ i j, S i j → ∀ t z, K i j t → SameRow Q t z → K i j z)
    (single : ∀ i j, S i j → ∀ t z, L i j t → L i j z → SameRow Q t z)
    (agree : ∀ i j, S i j → ∀ z, hs_rescale Q e o c K i j z ↔ L i j z) :
    SameRow Q e c ∧ ∀ i j, S i j → ∀ z, K i j z ↔ L i j z := by
  obtain ⟨ec,keep⟩ := hs_exact_overlap test old next (fun t => single a b test e t next) agree
  refine ⟨ec,?_⟩
  intro i j s z
  obtain ⟨t,k⟩ := total i j s
  exact ⟨keep i j s z,fun l => names i j s t z k (single i j s t z (keep i j s t k) l)⟩

/-- Before and after can have different carriers. The label map
    needs to distinguish the unit only. Neither equality of kernels
    nor identity of the unit action is assumed. -/
theorem hs_exact_extension {Y : Type} (F : X → X → X) (G : Y → Y → Y)
    (j : X → Y) (S : X → X → Prop) (test : S a b)
    (old : F a b = e) (next : G (j a) (j b) = j e)
    (distinguish : ∀ t, j t = j e → t = e)
    (agree : ∀ x y, S x y → ∀ z,
      hs_rescale Q e o c (fun i k t => F i k = t) x y z ↔ G (j x) (j y) = j z) :
    c = e ∧ ∀ x y, S x y → G (j x) (j y) = j (F x y) := by
  obtain ⟨_,_,hit⟩ := (agree a b test e).mpr next
  have jc := (agree a b test c).mp ⟨e,old,hs_exact_factor hit⟩
  have ce := distinguish c (jc.symm.trans next)
  cases ce
  exact ⟨rfl,fun x y s => (agree x y s _).mp
    (hs_exact_retain (K := fun i k t => F i k = t) rfl)⟩

/-- The function case on one carrier also supplies the unit law
    for the original readings, without a separate stability input. -/
theorem hs_exact_compare (F G : X → X → X)
    (old : F a b = e) (next : G a b = e)
    (agree : ∀ x y z, hs_rescale Q e o c (fun i j k => F i j = k) x y z ↔ G x y = z) :
    c = e ∧ (∀ x y, G x y = F x y) ∧
      ∀ d, (∀ x y z, hs_rescale Q e o d (fun i j k => F i j = k) x y z ↔ F x y = z) ↔ d = e := by
  obtain ⟨ce,same⟩ := hs_exact_extension (a := a) (b := b) (Q := Q) (c := c) (o := o)
    F G (fun i => i) (fun _ _ => True) True.intro old next (fun _ h => h) (fun i j _ => agree i j)
  cases ce
  have exactUnit : ∀ x y z, hs_rescale Q e o e (fun i j k => F i j = k) x y z ↔ F x y = z :=
    fun x y z => (agree x y z).trans
      ⟨fun h => (same x y True.intro).symm.trans h,fun h => (same x y True.intro).trans h⟩
  refine ⟨rfl,fun x y => same x y True.intro,?_⟩
  intro d
  constructor
  · intro h
    obtain ⟨_,_,m⟩ := (h a b e).mpr old
    exact ((h a b d).mp ⟨e,old,hs_exact_factor m⟩).symm.trans old
  rintro rfl
  exact exactUnit

#print axioms hs_exact_overlap
#print axioms hs_exact_overlap_rows
#print axioms hs_exact_extension
#print axioms hs_exact_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
