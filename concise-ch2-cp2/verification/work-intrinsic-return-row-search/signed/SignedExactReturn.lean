import SignedExactFlat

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

/-- Preserve every test while adding other names for output rows. -/
theorem hs_exact_saturate {H J : X → X → Prop} (p : pmv_pair Q H J) :
    pmv_pair Q (fun x u => ∃ v, H x v ∧ SameRow Q v u) J := by
  refine ⟨⟨?_,?_,?_⟩,p.2.1,?_⟩
  · intro i
    obtain ⟨j,ij⟩ := p.1.1 i
    exact ⟨j,j,ij,fun _ => Iff.rfl⟩
  · intro j
    obtain ⟨i,ij⟩ := p.1.2.1 j
    exact ⟨i,j,ij,fun _ => Iff.rfl⟩
  · rintro i j ⟨a,ia,aj⟩ k
    apply (p.1.2.2 ia k).trans
    constructor
    · rintro ⟨b,kb,ba⟩
      exact ⟨b,kb,fun t => (ba t).trans (aj t)⟩
    rintro ⟨b,kb,bj⟩
    exact ⟨b,kb,fun t => (bj t).trans (aj t).symm⟩
  rintro i j r s ⟨a,ia,ar⟩ js hit
  exact (ar s).mp (p.2.2 ia js hit)

/-- Coordinate-free substitution in the scalar and output slots. -/
theorem hs_exact_alias (cd : SameRow Q c d) (yz : SameRow Q y z)
    (mul : am_mul Q e o c x y) : am_mul Q e o d x z := by
  rcases mul with ⟨co,yo⟩|⟨H,J,p,ec,xy⟩
  · exact .inl ⟨fun t => (cd t).symm.trans (co t),fun t => (yz t).symm.trans (yo t)⟩
  exact .inr ⟨_,J,hs_exact_saturate p,⟨c,ec,cd⟩,⟨y,xy,yz⟩⟩

theorem hs_exact_substitute (cd : SameRow Q c d) :
    hs_rescale Q e o c K x y z ↔ hs_rescale Q e o d K x y z := by
  constructor
  · rintro ⟨a,hit,m⟩
    exact ⟨a,hit,hs_exact_alias cd (fun _ => Iff.rfl) m⟩
  rintro ⟨a,hit,m⟩
  exact ⟨a,hit,hs_exact_alias (fun t => (cd t).symm) (fun _ => Iff.rfl) m⟩

/-- The scale of the returning comparison is initially unspecified.
    Recover its unit and classify every other possible coefficient.
    In particular the identity action on K is a conclusion. -/
theorem hs_exact_return (unit : ConstantRow K o e)
    (unique : ∀ i, ConstantRow K o i → SameRow Q e i)
    (returned : ∃ c, ∀ x y z, hs_rescale Q e o c K x y z ↔ K x y z) (d : X) :
    (∀ x y z, hs_rescale Q e o d K x y z ↔ K x y z) ↔ SameRow Q e d := by
  refine ⟨hs_exact_necessary unit unique,?_⟩
  obtain ⟨c,same⟩ := returned
  have ec := hs_exact_necessary unit unique same
  intro ed x y z
  have dc : SameRow Q d c := fun t => (ed t).symm.trans (ec t)
  exact (hs_exact_substitute dc).trans (same x y z)

/-- The first return also supplies closure under output aliases. -/
theorem hs_exact_closed (same : ∀ x y z, hs_rescale Q e o c K x y z ↔ K x y z)
    (hit : K x y a) (ab : SameRow Q a b) : K x y b := by
  obtain ⟨t,old,m⟩ := (same x y a).mpr hit
  exact (same x y b).mp ⟨t,old,hs_exact_alias (fun _ => Iff.rfl) ab m⟩

/-- Exclusion requires no equality decision on the names. -/
theorem hs_exact_rival (unit : ConstantRow K o e)
    (unique : ∀ i, ConstantRow K o i → SameRow Q e i)
    (diff : ¬ SameRow Q e d) :
    ¬ ∀ x y z, hs_rescale Q e o d K x y z ↔ K x y z :=
  fun same => diff (hs_exact_necessary unit unique same)

/-- The identity correspondence is available even on a
    non-geometric table. Hence one direction of return is free. -/
theorem hs_exact_retain (hit : K x y z) : hs_rescale Q e o e K x y z := by
  have motion : LineMotion Q Eq :=
    ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩
  have pair : pmv_pair Q Eq Eq := ⟨motion,motion,by rintro _ _ _ _ rfl rfl h; exact h⟩
  exact ⟨z,hit,.inr ⟨Eq,Eq,pair,rfl,rfl⟩⟩

/-- Existence of an exactly returning scale is equivalent to
    consistency of the previous answers under unit evaluation. -/
theorem hs_exact_iff (unit : ConstantRow K o e)
    (unique : ∀ i, ConstantRow K o i → SameRow Q e i) :
    (∃ c, ∀ x y z, hs_rescale Q e o c K x y z ↔ K x y z) ↔
      ∀ x y a b, K x y a → am_mul Q e o e a b → K x y b := by
  constructor
  · intro returned x y a b hit ab
    have same := (hs_exact_return unit unique returned e).mpr (fun _ => Iff.rfl)
    exact (same x y b).mp ⟨a,hit,ab⟩
  intro keep
  exact ⟨e,fun x y z => ⟨fun ⟨a,hit,az⟩ => keep x y a z hit az,hs_exact_retain⟩⟩

/-- Use only single-valuedness at one old unit cell and one
    old blank cell. This conclusion does not quantify over
    transformations taken to be admissible state transitions. -/
theorem hs_exact_joint (zero : Origin (Links K) o) (unit : ConstantRow K o e)
    (one : ∀ i, K o o i → SameRow (Links K) e i)
    (hit : K x y o) (single : ∀ i, K x y i → SameRow (Links K) i o)
    (returned : ∃ c, ∀ a b z, hs_rescale (Links K) e o c K a b z ↔ K a b z) :
    (∀ d, (∀ a b z, hs_rescale (Links K) e o d K a b z ↔ K a b z) ↔ SameRow (Links K) e d) ∧
    ¬ ∀ t, Aligned (Links K) e t := by
  have law := hs_exact_return unit (fun i r => one i (r o)) returned
  exact ⟨law,hs_exact_direction zero unit hit single ((law e).mpr (fun _ => Iff.rfl))⟩

#print axioms hs_exact_saturate
#print axioms hs_exact_alias
#print axioms hs_exact_substitute
#print axioms hs_exact_return
#print axioms hs_exact_closed
#print axioms hs_exact_rival
#print axioms hs_exact_retain
#print axioms hs_exact_iff
#print axioms hs_exact_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
