import Init

set_option autoImplicit false

set_option genInjectivity false

namespace Concise.NativeIncidencePlane

variable {X : Type}

def Origin (P : X → X → Prop) (x : X) : Prop := ∀ y, ¬ P x y

#print axioms Origin

end Concise.NativeIncidencePlane

namespace Concise.NativeIncidencePlane

variable {X : Type}

def Radial (P : X → X → Prop) (x y : X) : Prop :=
  x=y ∨ ¬ ∃ z, P x z ∧ P y z

#print axioms Radial

end Concise.NativeIncidencePlane

namespace Concise.NativeIncidenceDiagram.LocalBook

variable {X : Type}

def SameRow (Q : X → X → Prop) (x y : X) := ∀ z, Q x z ↔ Q y z

#print axioms SameRow

end Concise.NativeIncidenceDiagram.LocalBook

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile

variable {X : Type}

def ConstantRow (K : X → X → X → Prop) (x z : X) := ∀ y, K x y z

#print axioms ConstantRow

end Concise.NativeIncidenceDiagram.LocalBook.Profile

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile

variable {X : Type}

def KernelEdges (K : X → X → X → Prop) (x y : X) :=
  ∃ z w, K x y z ∧ ConstantRow K z w

#print axioms KernelEdges

end Concise.NativeIncidenceDiagram.LocalBook.Profile

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

open Concise.NativeIncidencePlane (Radial)

variable {X : Type}

def Aligned (Q : X → X → Prop) (x y : X) :=
  ∃ z, Radial Q x z ∧ SameRow Q z y

#print axioms Aligned

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type}

def LineMotion (Q T : X → X → Prop) :=
  (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧
    ∀ {x y}, T x y → ∀ k, Aligned Q k x ↔ Aligned Q k y

#print axioms LineMotion

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type}

def Links (K : X → X → X → Prop) (x y : X) := KernelEdges K x y ∨ KernelEdges K y x

#print axioms Links

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

variable {X : Type}

def pmv_pair (Q H J : X → X → Prop) :=
  LineMotion Q H ∧ LineMotion Q J ∧
  ∀ {x y u v}, H x u → J y v → Q x y → Q u v

#print axioms pmv_pair

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

variable {X : Type}

def am_mul (Q : X → X → Prop) (e o a x y : X) :=
  (SameRow Q a o ∧ SameRow Q y o) ∨ ∃ H J, pmv_pair Q H J ∧ H e a ∧ H x y

#print axioms am_mul

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

open Concise.NativeIncidencePlane (Origin)

open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

variable {X : Type}

def hs_rectangle (Q : X → X → Prop) (e : X) :=
  let step (v x y : X) := ∃ H G, pmv_pair Q H G ∧ H x y ∧ G v e
  ∀ a b, Aligned Q e a → Aligned Q e b → Origin Q a ∨ Origin Q b ∨
    ∃ u v p q t, step v e u ∧ step v u a ∧ step q e p ∧ step q p b ∧
      step v p t ∧ step q u t

#print axioms hs_rectangle

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint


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

/-- Rescale the output only. The inputs, multiplication rule and
    unit names are the same on both sides of the comparison. -/
def hs_rescale (Q : X → X → Prop) (e o c : X) (K : X → X → X → Prop)
    (x y z : X) : Prop :=
  ∃ t, K x y t ∧ am_mul Q e o c t z

/-- Any occurrence of multiplication by c supplies c times e.
    For a motion, use the very same image of e twice. -/
theorem hs_exact_factor (hit : am_mul Q e o c x y) : am_mul Q e o c e c := by
  rcases hit with ⟨zero,_⟩|⟨H,J,p,ec,_⟩
  · exact .inl ⟨zero,zero⟩
  exact .inr ⟨H,J,p,ec,ec⟩

/-- No scalar laws, chosen nonzero factor or marked geometry.
    The returned table itself witnesses that the factor acts. -/
theorem hs_exact_constant (unit : ConstantRow K o e)
    (same : ∀ x y z, hs_rescale Q e o c K x y z ↔ K x y z) :
    ConstantRow K o c := by
  obtain ⟨_,_,hit⟩ := (same o o e).mpr (unit o)
  exact fun y => (same o y c).mp ⟨e,unit y,hs_exact_factor hit⟩

/-- The coefficient is determined at any one old unit reading
    if that reading is single valued up to contact rows. -/
theorem hs_exact_cell (one : K x y e) (single : ∀ z, K x y z → SameRow Q e z)
    (same : ∀ z, hs_rescale Q e o c K x y z ↔ K x y z) :
    SameRow Q e c := by
  obtain ⟨_,_,hit⟩ := (same e).mpr one
  exact single c ((same c).mp ⟨e,one,hs_exact_factor hit⟩)

/-- A scaled and an unscaled evaluation at the same unit can
    only agree if the coefficient represents the unit. -/
theorem hs_exact_necessary (unit : ConstantRow K o e)
    (unique : ∀ i, ConstantRow K o i → SameRow Q e i)
    (same : ∀ x y z, hs_rescale Q e o c K x y z ↔ K x y z) :
    SameRow Q e c :=
  unique c (hs_exact_constant unit same)

/-- No output at the old unit can become the blank. The zero
    coefficient is excluded even without a uniqueness argument. -/
theorem hs_exact_zero (unit : ConstantRow K o e) (zero : Origin (Links K) o) :
    ¬ ∀ x y z, hs_rescale (Links K) e o o K x y z ↔ K x y z := by
  intro same
  have row := hs_exact_constant unit same
  exact zero o (.inl ⟨o,e,row o,unit⟩)

/-- If a non-unit factor actually acts, every column of the
    constant row supplies an explicit disagreement. -/
theorem hs_exact_mismatch (unit : ConstantRow K o e)
    (single : ∀ y z, K o y z → SameRow Q e z)
    (live : am_mul Q e o c x y) (diff : ¬ SameRow Q e c) (v : X) :
    hs_rescale Q e o c K o v c ∧ ¬ K o v c :=
  ⟨⟨e,unit v,hs_exact_factor live⟩,fun h => diff (single v c h)⟩

#print axioms hs_rescale
#print axioms hs_exact_factor
#print axioms hs_exact_constant
#print axioms hs_exact_cell
#print axioms hs_exact_necessary
#print axioms hs_exact_zero
#print axioms hs_exact_mismatch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint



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

/-- Exchange the two arguments of alignment directly, before
    having any arithmetic or symmetry theorem. -/
theorem hs_exact_flip (h : Aligned Q x y) : Aligned Q y x := by
  obtain ⟨a,r|r,s⟩ := h
  · cases r
    exact ⟨y,.inl rfl,fun t => (s t).symm⟩
  exact ⟨x,.inr (fun ⟨t,yt,xt⟩ => r ⟨t,xt,(s t).mpr yt⟩),fun _ => Iff.rfl⟩

/-- A proposed extra output o ↦ e is compatible with all old
    directional comparisons exactly in the collapsed case. -/
theorem hs_exact_trial (zero : Origin Q o) :
    (∀ t, Aligned Q e t) ↔
      pmv_pair Q (fun x y => x = y ∨ (x = o ∧ y = e)) Eq := by
  have blank (k : X) : Aligned Q k o :=
    ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ => Iff.rfl⟩
  constructor
  · intro flat
    refine ⟨⟨fun x => ⟨x,.inl rfl⟩,fun y => ⟨y,.inl rfl⟩,?_⟩,
      ⟨fun x => ⟨x,rfl⟩,fun y => ⟨y,rfl⟩,?_⟩,?_⟩
    · rintro x y (rfl|⟨rfl,rfl⟩) k
      · exact Iff.rfl
      exact ⟨fun _ => hs_exact_flip (flat k),fun _ => blank k⟩
    · rintro x y rfl k
      exact Iff.rfl
    rintro x y u v (rfl|⟨rfl,rfl⟩) rfl hit
    · exact hit
    exact (zero _ hit).elim
  intro trial k
  have move := trial.1.2.2 (x := o) (y := e) (.inr ⟨rfl,rfl⟩) k
  exact hs_exact_flip (move.mp (blank k))

/-- On a collapsed contact table the candidate unit multiplication
    sends the blank to the unit. Conversely any such reading forces
    collapse, even when the coefficient is represented by the blank. -/
theorem hs_exact_collapse (zero : Origin Q o) :
    am_mul Q e o e o e ↔ ∀ t, Aligned Q e t := by
  constructor
  · rintro (⟨eq,_⟩|⟨H,J,p,_,oe⟩) t
    · exact ⟨t,.inr (fun ⟨u,eu,_⟩ => zero u ((eq u).mp eu)),fun _ => Iff.rfl⟩
    have blank : Aligned Q t o :=
      ⟨o,.inr (fun ⟨u,_,ou⟩ => zero u ou),fun _ => Iff.rfl⟩
    exact hs_exact_flip ((p.1.2.2 oe t).mp blank)
  intro flat
  exact .inr ⟨_,Eq,(hs_exact_trial zero).mp flat,.inl rfl,.inr ⟨rfl,rfl⟩⟩

/-- Only the output of one multiplication is tested. There is no
    premise that every candidate correspondence is a state change. -/
theorem hs_exact_nonflat (zero : Origin Q o) (hit : K x y o) (miss : ¬ K x y e)
    (returnAt : hs_rescale Q e o e K x y e → K x y e) :
    ¬ ∀ t, Aligned Q e t :=
  fun flat => miss (returnAt ⟨o,hit,(hs_exact_collapse zero).mpr flat⟩)

/-- The unit and blank must differ on any unchanged table with a
    constant row at a blank, without a separation hypothesis. -/
theorem hs_exact_distinct (zero : Origin (Links K) o) (unit : ConstantRow K o e)
    (eq : ∀ x y z, hs_rescale (Links K) e o e K x y z ↔ K x y z) :
    ¬ SameRow (Links K) e o := by
  intro eo
  have hit : K o o o := (eq o o o).mp ⟨e,unit o,.inl ⟨eo,fun _ => Iff.rfl⟩⟩
  exact zero o (.inl ⟨o,e,hit,unit⟩)

/-- The old zero reading need only be unambiguous up to rows. -/
theorem hs_exact_direction (zero : Origin (Links K) o) (unit : ConstantRow K o e)
    (hit : K x y o) (single : ∀ z, K x y z → SameRow (Links K) z o)
    (eq : ∀ x y z, hs_rescale (Links K) e o e K x y z ↔ K x y z) :
    ¬ ∀ t, Aligned (Links K) e t :=
  hs_exact_nonflat zero hit (fun h => hs_exact_distinct zero unit eq (single e h))
    (eq x y e).mp

#print axioms hs_exact_flip
#print axioms hs_exact_trial
#print axioms hs_exact_collapse
#print axioms hs_exact_nonflat
#print axioms hs_exact_distinct
#print axioms hs_exact_direction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint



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
variable {H : X → X → Prop}

/-- A row change that keeps every column in place either preserves
    the row or starts at a blank. No negative contact is assumed. -/
theorem hs_exact_split (p : pmv_pair Q H Eq) (xy : H x y) :
    SameRow Q x y ∨ Origin Q x := by
  have xx : Aligned Q x x := ⟨x,.inl rfl,fun _ => Iff.rfl⟩
  obtain ⟨a,rfl|none,ay⟩ := (p.1.2.2 xy x).mp xx
  · exact .inl ay
  exact .inr (fun t xt => none ⟨t,xt,(ay t).mpr (p.2.2 xy (Eq.refl t) xt)⟩)

/-- A fixed column forces the image of the unit to agree with
    that unit. Enlarge the correspondence by equivalent names to
    obtain the very same representative in the multiplication. -/
theorem hs_exact_product (live : ¬ Origin Q e) (p : pmv_pair Q H Eq)
    (xy : H x y) : am_mul Q e o e x y := by
  obtain ⟨u,eu⟩ := p.1.1 e
  have row := (hs_exact_split p eu).resolve_right live
  exact .inr ⟨_,Eq,hs_exact_saturate p,⟨u,eu,fun t => (row t).symm⟩,
    ⟨y,xy,fun _ => Iff.rfl⟩⟩

/-- Return at a single coefficient forces every positive
    correspondence with columns fixed to preserve all rows.
    At a blank the earlier zero answer supplies the missing test. -/
theorem hs_exact_motion (zero : Origin (Links K) o) (unit : ConstantRow K o e)
    (one : ∀ i, K o o i → SameRow (Links K) e i)
    (hit : K a b o) (single : ∀ i, K a b i → SameRow (Links K) i o)
    (returned : ∃ c, ∀ i j z, hs_rescale (Links K) e o c K i j z ↔ K i j z)
    (p : pmv_pair (Links K) H Eq) (xy : H x y) : SameRow (Links K) x y := by
  rcases hs_exact_split p xy with row|blank
  · exact row
  have law := hs_exact_return unit (fun i r => one i (r o)) returned
  have same := (law e).mpr (fun _ => Iff.rfl)
  have live : ¬ Origin (Links K) e := fun h => hs_exact_distinct zero unit same
    (fun t => ⟨fun k => (h t k).elim,fun k => (zero t k).elim⟩)
  have ox : SameRow (Links K) o x :=
    fun t => ⟨fun k => (zero t k).elim,fun k => (blank t k).elim⟩
  have out := (same a b y).mp
    ⟨x,hs_exact_closed same hit ox,hs_exact_product live p xy⟩
  exact fun t => (ox t).symm.trans (single y out t).symm

/-- Compare each direction and each affirmative contact just once.
    The conjunction is itself a total, onto row correspondence
    containing every possible forward move with columns fixed. -/
theorem hs_exact_largest (Q : X → X → Prop) :
    let R (x y : X) := (∀ k, Aligned Q k x ↔ Aligned Q k y) ∧ (∀ k, Q x k → Q y k)
    pmv_pair Q R Eq ∧ ∀ H, pmv_pair Q H Eq → ∀ x y, H x y → R x y := by
  intro R
  have refl (t : X) : R t t := ⟨fun _ => Iff.rfl,fun _ h => h⟩
  refine ⟨⟨⟨fun i => ⟨i,refl i⟩,fun i => ⟨i,refl i⟩,fun h => h.1⟩,
    ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,?_⟩,?_⟩,?_⟩
  · rintro _ _ rfl _
    exact Iff.rfl
  · rintro _ _ _ _ h rfl k
    exact h.2 _ k
  exact fun _ p _ _ xy => ⟨p.1.2.2 xy,fun k => p.2.2 xy (Eq.refl k)⟩

/-- With these two unambiguous readings the largest correspondence
    is exactly equality of rows. No choice of an action is needed. -/
theorem hs_exact_all (zero : Origin (Links K) o) (unit : ConstantRow K o e)
    (one : ∀ i, K o o i → SameRow (Links K) e i)
    (hit : K a b o) (single : ∀ i, K a b i → SameRow (Links K) i o)
    (returned : ∃ c, ∀ i j z, hs_rescale (Links K) e o c K i j z ↔ K i j z) :
    SameRow (Links K) x y ↔
      (∀ k, Aligned (Links K) k x ↔ Aligned (Links K) k y) ∧
      (∀ k, Links K x k → Links K y k) := by
  constructor
  · intro row
    refine ⟨?_,fun k => (row k).mp⟩
    intro k
    constructor
    · rintro ⟨i,r,ix⟩
      exact ⟨i,r,fun t => (ix t).trans (row t)⟩
    rintro ⟨i,r,iy⟩
    exact ⟨i,r,fun t => (iy t).trans (row t).symm⟩
  exact hs_exact_motion zero unit one hit single returned (hs_exact_largest (Links K)).1

/-- The previously supplied universal kernel-preservation test
    reduces to the requirement that names of one row are
    interchangeable as first inputs. Neither side requires choosing a preferred name. -/
theorem hs_exact_scope (zero : Origin (Links K) o) (unit : ConstantRow K o e)
    (one : ∀ i, K o o i → SameRow (Links K) e i)
    (hit : K a b o) (single : ∀ i, K a b i → SameRow (Links K) i o)
    (returned : ∃ c, ∀ i j z, hs_rescale (Links K) e o c K i j z ↔ K i j z) :
    (∀ H, pmv_pair (Links K) H Eq → ∀ x u, H x u → ∀ y z, K x y z ↔ K u y z) ↔
    (∀ x u, SameRow (Links K) x u → ∀ y z, K x y z ↔ K u y z) := by
  constructor
  · intro all i j ij
    exact all _ (hs_exact_largest (Links K)).1 i j
      ((hs_exact_all zero unit one hit single returned).mp ij)
  exact fun names _ p _ _ ij =>
    names _ _ (hs_exact_motion zero unit one hit single returned p ij)

#print axioms hs_exact_split
#print axioms hs_exact_product
#print axioms hs_exact_motion
#print axioms hs_exact_largest
#print axioms hs_exact_all
#print axioms hs_exact_scope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint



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

/-- For a function there is a single answer at a specified input.
    The coefficient then agrees as a name, with no row conversion. -/
theorem hs_exact_function (F : X → X → X) (unit : ∀ y, F o y = e)
    (returned : ∃ c, ∀ x y z, hs_rescale Q e o c (fun i j k => F i j = k) x y z ↔ F x y = z)
    (d : X) :
    (∀ x y z, hs_rescale Q e o d (fun i j k => F i j = k) x y z ↔ F x y = z) ↔ d = e := by
  have recover {c : X} (same : ∀ x y z,
      hs_rescale Q e o c (fun i j k => F i j = k) x y z ↔ F x y = z) : c = e :=
    (hs_exact_constant (K := fun i j k => F i j = k) unit same o).symm.trans (unit o)
  refine ⟨recover,?_⟩
  obtain ⟨c,same⟩ := returned
  intro de
  have dc := de.trans (recover same).symm
  cases dc
  exact same

/-- A two-sided unit row and one differing value suffice to
    show that its index is blank. No input contact rule is required. -/
theorem hs_exact_blank (F : X → X → X) (left : ∀ y, F o y = e)
    (right : ∀ x, F x o = e) (change : F e e ≠ e) :
    Origin (Links (fun i j k => F i j = k)) o := by
  have impossible (a b : X) (ea : e = a)
      (row : ConstantRow (fun i j k => F i j = k) a b) : False := by
    cases ea
    exact change ((row e).trans ((row o).symm.trans (right e)))
  rintro y (⟨a,b,h,r⟩|⟨a,b,h,r⟩)
  · exact impossible a b ((left y).symm.trans h) r
  exact impossible a b ((right y).symm.trans h) r

/-- Both unit readings and a zero on the unit diagonal. Return
    forces literal unit scale and excludes the collapsed direction. -/
theorem hs_exact_graph (F : X → X → X) (left : ∀ y, F o y = e)
    (right : ∀ x, F x o = e) (diag : F e e = o) (ne : o ≠ e)
    (returned : ∃ c, ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) e o c
      (fun x y t => F x y = t) i j z ↔ F i j = z) :
    let K := fun x y t => F x y = t
    (∀ d, (∀ i j z, hs_rescale (Links K) e o d K i j z ↔ K i j z) ↔ d = e) ∧
    Origin (Links K) o ∧ Links K e e ∧ (¬ ∀ t, Aligned (Links K) e t) ∧
    (∀ H, pmv_pair (Links K) H Eq → ∀ i j, H i j → SameRow (Links K) i j) := by
  intro K
  have zero := hs_exact_blank F left right (fun h => ne (diag.symm.trans h))
  have first : ConstantRow K o e := left
  have one : ∀ i, K o o i → SameRow (Links K) e i := by
    intro i h
    have eq : e = i := (left o).symm.trans h
    cases eq
    exact fun _ => Iff.rfl
  have single : ∀ i, K e e i → SameRow (Links K) i o := by
    intro i h
    have eq : o = i := diag.symm.trans h
    cases eq
    exact fun _ => Iff.rfl
  have rule := hs_exact_joint zero first one (x := e) (y := e) diag single returned
  exact ⟨hs_exact_function F left returned,zero,.inl ⟨o,e,diag,first⟩,rule.2,
    fun _ p _ _ ij => hs_exact_motion zero first one diag single returned p ij⟩

/-- On a two-valued table with this symmetry, a contact means a
    zero answer. This lemma does not refer to the two geometric faces. -/
theorem hs_exact_binary (F : X → X → X) (left : ∀ y, F o y = e)
    (right : ∀ x, F x o = e) (diag : F e e = o) (ne : o ≠ e)
    (sym : ∀ x y, F x y = F y x) (two : ∀ x y, F x y = o ∨ F x y = e) (x y : X) :
    Links (fun i j k => F i j = k) x y ↔ F x y = o := by
  have get (a b c d : X) (hit : F a b = c)
      (row : ConstantRow (fun i j k => F i j = k) c d) : F a b = o := by
    rcases two a b with h|h
    · exact h
    have eq : e = c := h.symm.trans hit
    cases eq
    exact (ne (diag.symm.trans ((row e).trans ((row o).symm.trans (right e))))).elim
  constructor
  · rintro (⟨c,d,h,r⟩|⟨c,d,h,r⟩)
    · exact get x y c d h r
    exact (sym x y).trans (get y x c d h r)
  exact fun h => .inl ⟨o,e,h,left⟩

/-- A sufficient test for exact return of a binary function. At
    zero every direction is visible. At the unit two appearances
    of one input must share a contact. -/
theorem hs_exact_binary_return (F : X → X → X)
    (two : ∀ x y, F x y = o ∨ F x y = e)
    (zero : Origin Q o) (loop : Q e e)
    (blank : ∀ z, (∀ k, Aligned Q k z) → z = o)
    (unit : ∀ z, SameRow Q e z → z = e) (x y z : X) :
    hs_rescale Q e o e (fun i j k => F i j = k) x y z ↔ F x y = z := by
  refine ⟨?_,hs_exact_retain (K := fun i j k => F i j = k)⟩
  rintro ⟨u,h,⟨eo,_⟩|⟨H,J,p,ee,uz⟩⟩
  · exact (zero e ((eo e).mp loop)).elim
  rcases two x y with xo|xe
  · have uo : u = o := h.symm.trans xo
    have oz : H o z := uo ▸ uz
    exact xo.trans (blank z (fun k =>
      (p.1.2.2 oz k).mp ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ => Iff.rfl⟩)).symm
  have ue : u = e := h.symm.trans xe
  have ez : H e z := ue ▸ uz
  obtain ⟨b,eb⟩ := p.2.1.1 e
  have al : Aligned Q e z := (p.1.2.2 ez e).mp ⟨e,.inl rfl,fun _ => Iff.rfl⟩
  obtain ⟨a,rfl|none,az⟩ := al
  · exact xe.trans (unit z az).symm
  exact (none ⟨b,p.2.2 ee eb loop,(az b).mpr (p.2.2 ez eb loop)⟩).elim

#print axioms hs_exact_function
#print axioms hs_exact_blank
#print axioms hs_exact_graph
#print axioms hs_exact_binary
#print axioms hs_exact_binary_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint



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

/-- A constant row must name the same value as the old one.
    If the unit itself indexed a constant row, its contacts would
    coincide with those of the old row. The zero clause would
    then force every answer, and hence every name, to coincide. -/
theorem hs_exact_index (F : X → X → X) (left : ∀ y, F o y = e)
    (right : ∀ i, F i o = e) (many : ¬ ∀ t, t = e)
    (scale : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) e o e
      (fun x y t => F x y = t) i j z ↔ F i j = z) :
    let K := fun x y t => F x y = t
    ∀ t, ¬ ConstantRow K e t := by
  intro K
  have value {i t : X} (row : ConstantRow K i t) (j : X) : F i j = e :=
    (row j).trans ((row o).symm.trans (right i))
  intro t row
  have eo : SameRow (Links K) e o := fun j =>
    ⟨fun _ => .inl ⟨e,t,left j,row⟩,fun _ => .inl ⟨e,t,value row j,row⟩⟩
  have constant (i j : X) : F i j = o :=
    (scale i j o).mp ⟨F i j,rfl,.inl ⟨eo,fun _ => Iff.rfl⟩⟩
  have all (i j : X) : Links K i j := .inl ⟨o,e,constant i j,left⟩
  apply many
  intro i
  have ei : SameRow (Links K) e i := fun j => ⟨fun _ => all i j,fun _ => all e j⟩
  exact (hs_exact_closed (K := K) scale (x := o) (y := o) (left o) ei).symm.trans (left o)

/-- If all directional comparisons hold, a blank can cover
    every target while all active inputs are sent to one edge.
    In particular the scale fixing e could send every value to e. -/
theorem hs_exact_fold (sym : ∀ i j, Q i j → Q j i)
    (zero : Origin Q o) (all : ∀ i j, Aligned Q i j) (hit : Q e a) (t : X) :
    am_mul Q e o e t e := by
  let step (b i j : X) := i = o ∨ j = b
  have line (b : X) : LineMotion Q (step b) :=
    ⟨fun _ => ⟨b,.inr rfl⟩,fun _ => ⟨o,.inl rfl⟩,
      fun {_ _} _ k => ⟨fun _ => all k _,fun _ => all k _⟩⟩
  have move : pmv_pair Q (step e) (step a) := by
    refine ⟨line e,line a,?_⟩
    intro i j u v iu jv ij
    rcases iu with rfl|rfl
    · exact (zero j ij).elim
    rcases jv with rfl|rfl
    · exact (zero i (sym i _ ij)).elim
    exact hit
  exact .inr ⟨_,_,move,.inr rfl,.inr rfl⟩

/-- Constant readings at the two sides of the old origin suffice.
    No exchange of other entries is used in this comparison. -/
theorem hs_exact_directions (F G : X → X → X)
    (left : ∀ y, F o y = e) (right : ∀ i, F i o = e)
    (many : ¬ ∀ t, t = e) (next : G o o = e)
    (agree : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) e o c
      (fun x y t => F x y = t) i j z ↔ G i j = z) :
    let K := fun x y t => F x y = t
    let Q := Links K
    c = e ∧ (∀ i j, G i j = F i j) ∧
    Origin Q o ∧ (¬ Origin Q e) ∧ (¬ ∀ i j, Aligned Q i j) := by
  intro K Q
  obtain ⟨ce,same,law⟩ := hs_exact_compare (o := o) F G (left o) next agree
  have scale := (law e).mpr rfl
  have avoid := hs_exact_index F left right many scale
  have zero : Origin Q o := by
    rintro j (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
    · have ez : e = z := (left j).symm.trans h
      cases ez
      exact avoid w r
    have ez : e = z := (right j).symm.trans h
    cases ez
    exact avoid w r
  have live : ¬ Origin Q e := fun h => hs_exact_distinct zero left scale
    (fun t => ⟨fun k => (h t k).elim,fun k => (zero t k).elim⟩)
  refine ⟨ce,same,zero,live,?_⟩
  intro all
  apply live
  intro j edge
  apply avoid e
  intro k
  exact (scale e k e).mp ⟨F e k,rfl,hs_exact_fold
    (fun _ _ r => r.elim Or.inr Or.inl) zero all edge (F e k)⟩

/-- The joint placement test only has to supply access along the
    unit direction. Each step preserves the direction comparisons
    of the first argument, even without reflection of contacts. -/
theorem hs_exact_access (off : ¬ ∀ i j, Aligned Q i j)
    (reach : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ b H J U V, pmv_pair Q H J ∧ H e b ∧ pmv_pair Q U V ∧ U b a) :
    ¬ ∀ t, Aligned Q e t := by
  intro flat
  apply off
  intro i j
  rcases reach j (flat j) with blank|⟨_,_,_,_,_,p,h,q,u⟩
  · exact ⟨j,.inr (fun ⟨k,_,jk⟩ => blank k jk),fun _ => Iff.rfl⟩
  exact (q.1.2.2 u i).mp ((p.1.2.2 h i).mp (hs_exact_flip (flat i)))

/-- When unit readings are symmetric, every constant row is blank.
    A constant row occurring as an answer must be the old origin. -/
theorem hs_exact_origin (F : X → X → X) (left : ∀ y, F o y = e)
    (swap : ∀ i j, F i j = e → F j i = e) (many : ¬ ∀ t, t = e)
    (scale : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) e o e
      (fun x y t => F x y = t) i j z ↔ F i j = z) :
    let K := fun x y t => F x y = t
    Origin (Links K) o ∧ ∀ i j, KernelEdges K i j ↔ F i j = o := by
  intro K
  have value {i t : X} (row : ConstantRow K i t) (j : X) : F i j = e :=
    (row j).trans ((row o).symm.trans (swap _ _ (left i)))
  have impossible := hs_exact_index F left (fun i => swap _ _ (left i)) many scale
  have blank {i t : X} (row : ConstantRow K i t) : Origin (Links K) i := by
    rintro j (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
    · have ez : e = z := (value row j).symm.trans h
      cases ez
      exact impossible w r
    have ez : e = z := (swap _ _ (value row j)).symm.trans h
    cases ez
    exact impossible w r
  have zero := blank (i := o) (t := e) left
  refine ⟨zero,?_⟩
  intro i j
  constructor
  · rintro ⟨z,w,h,r⟩
    have zo : SameRow (Links K) z o := fun k =>
      ⟨fun hit => (blank r k hit).elim,fun hit => (zero k hit).elim⟩
    exact hs_exact_closed (K := K) scale (x := i) (y := j) h zo
  exact fun h => ⟨o,e,h,left⟩

/-- The old constant row identifies the unit. Reversing a unit
    reading is enough. No value at the unit diagonal, old zero
    reading, distinguished second direction or inequality between
    the two marks is supplied. -/
theorem hs_exact_intrinsic (F G : X → X → X)
    (left : ∀ y, F o y = e) (swap : ∀ i j, F i j = e → F j i = e)
    (many : ¬ ∀ t, t = e) (next : G o o = e)
    (agree : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) e o c
      (fun x y t => F x y = t) i j z ↔ G i j = z) :
    let K := fun x y t => F x y = t
    let Q := Links K
    c = e ∧ (∀ i j, G i j = F i j) ∧
    (∀ d, (∀ i j z, hs_rescale Q e o d K i j z ↔ K i j z) ↔ d = e) ∧
    o ≠ e ∧ Origin Q o ∧ (∀ i j, Q i j ↔ F i j = o ∨ F j i = o) ∧
    (¬ ¬ ∃ i j, F i j = o) ∧ (¬ ∀ t, Aligned Q e t) ∧
    (∀ H, pmv_pair Q H Eq → ∀ i j, H i j → SameRow Q i j) := by
  intro K Q
  obtain ⟨ce,same,law⟩ := hs_exact_compare (o := o) F G (left o) next agree
  have scale := (law e).mpr rfl
  obtain ⟨zero,edge⟩ := hs_exact_origin (o := o) F left swap many scale
  have unit : ConstantRow K o e := left
  have live : ¬ Origin Q e := fun h => hs_exact_distinct zero unit scale
    (fun t => ⟨fun k => (h t k).elim,fun k => (zero t k).elim⟩)
  have ne : o ≠ e := fun h => live (h ▸ zero)
  have read (i j : X) : Q i j ↔ F i j = o ∨ F j i = o := by
    constructor
    · exact fun h => h.elim (fun r => .inl ((edge i j).mp r)) (fun r => .inr ((edge j i).mp r))
    exact fun h => h.elim (fun r => .inl ((edge i j).mpr r)) (fun r => .inr ((edge j i).mpr r))
  have existsZero : ¬ ¬ ∃ i j, F i j = o :=
    fun none => live (fun j h => ((read e j).mp h).elim
      (fun eq => none ⟨e,j,eq⟩) (fun eq => none ⟨j,e,eq⟩))
  have single {i j : X} (hit : F i j = o) : ∀ t, K i j t → SameRow Q t o := by
    intro t h
    have eq : t = o := h.symm.trans hit
    cases eq
    exact fun _ => Iff.rfl
  refine ⟨ce,same,law,ne,zero,read,existsZero,?_,?_⟩
  · intro flat
    apply existsZero
    rintro ⟨i,j,h⟩
    exact hs_exact_direction zero unit (x := i) (y := j) h (single h) scale flat
  intro H p i j ij
  rcases hs_exact_split p ij with rows|blank
  · exact rows
  have empty : Origin Q j := by
    intro k jk
    apply existsZero
    rintro ⟨a,b,hit⟩
    have row : SameRow Q o i :=
      fun k => ⟨fun h => (zero k h).elim,fun h => (blank k h).elim⟩
    have answer := hs_exact_closed (K := K) scale (x := a) (y := b) hit row
    have out := (scale a b j).mp ⟨i,answer,hs_exact_product live p ij⟩
    exact zero k ((single hit j out k).mp jk)
  exact fun k => ⟨fun h => (blank k h).elim,fun h => (empty k h).elim⟩

#print axioms hs_exact_index
#print axioms hs_exact_fold
#print axioms hs_exact_directions
#print axioms hs_exact_access
#print axioms hs_exact_origin
#print axioms hs_exact_intrinsic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint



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

/-- Compare two kernels with no named unit parameter. The old
    intersection names the unit. Of the six placements only the
    first two at equal targets are needed to transport alignment. -/
theorem hs_exact_placement (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (agree : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ G i j = z)
    (joint : hs_rectangle (Links (fun x y t => F x y = t)) (F o o)) :
    let Q := Links (fun x y t => F x y = t)
    c = F o o ∧ (∀ i j, G i j = F i j) ∧
      Origin Q o ∧ (¬ Origin Q (F o o)) ∧ (¬ ∀ t, Aligned Q (F o o) t) := by
  intro Q
  obtain ⟨ce,same,zero,live,off⟩ := hs_exact_directions F G left right many next agree
  refine ⟨ce,same,zero,live,hs_exact_access off ?_⟩
  intro a ea
  rcases joint a a ea ea with blank|blank|⟨u,_,_,_,_,first,second,_⟩
  · exact .inl blank
  · exact .inl blank
  obtain ⟨H,J,p,eu,_⟩ := first
  obtain ⟨U,V,q,ua,_⟩ := second
  exact .inr ⟨u,H,J,U,V,p,eu,q,ua⟩

#print axioms hs_exact_placement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint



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

/-- Rescale all three names in a comparison by the same coefficient.
    The witnesses for the three multiplications need not be chosen
    together. This is the direct image of a relation, pointwise. -/
def hs_scale_table (Q : X → X → Prop) (e o c : X) (K : X → X → X → Prop)
    (x y z : X) : Prop :=
  ∃ i j k, K i j k ∧ am_mul Q e o c i x ∧ am_mul Q e o c j y ∧ am_mul Q e o c k z

theorem hs_exact_id (Q : X → X → Prop) : pmv_pair Q Eq Eq := by
  have line : LineMotion Q Eq :=
    ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩
  exact ⟨line,line,by rintro _ _ _ _ rfl rfl h; exact h⟩

theorem hs_exact_name (h : SameRow Q x y) : am_mul Q e o e x y :=
  hs_exact_alias (fun _ => Iff.rfl) h (.inr ⟨Eq,Eq,hs_exact_id Q,rfl,rfl⟩)

/-- The incidence row of the old two-sided constant entry is
    either empty or contains every name, in implication form. -/
theorem hs_exact_anchor (F : X → X → X) (left : ∀ y, F o y = e)
    (right : ∀ i, F i o = e) :
    let Q := Links (fun i j k => F i j = k)
    ∀ i j, Q o i → Q o j := by
  intro Q i j
  rintro (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
  · exact .inl ⟨z,w,(left j).trans ((left i).symm.trans h),r⟩
  exact .inl ⟨z,w,(left j).trans ((right i).symm.trans h),r⟩

/-- Enlarge one motion by o ↦ o. There is no requirement that
    the given motion already return the index of the constant row. -/
theorem hs_exact_add_origin {H J : X → X → Prop} (p : pmv_pair Q H J)
    (anchor : ∀ i j, Q o i → Q o j) :
    pmv_pair Q (fun i j => H i j ∨ (i = o ∧ j = o)) J := by
  refine ⟨⟨?_,?_,?_⟩,p.2.1,?_⟩
  · intro i
    obtain ⟨j,h⟩ := p.1.1 i
    exact ⟨j,.inl h⟩
  · intro j
    obtain ⟨i,h⟩ := p.1.2.1 j
    exact ⟨i,.inl h⟩
  · rintro i j (h|⟨rfl,rfl⟩) k
    · exact p.1.2.2 h k
    exact Iff.rfl
  rintro i j u v (h|⟨rfl,rfl⟩) jv hit
  · exact p.2.2 h jv hit
  exact anchor j v hit

theorem hs_exact_anchor_scale (anchor : ∀ i j, Q o i → Q o j)
    (hit : am_mul Q e o c a b) : am_mul Q e o c o o := by
  rcases hit with ⟨co,_⟩|⟨H,J,p,ec,_⟩
  · exact .inl ⟨co,fun _ => Iff.rfl⟩
  exact .inr ⟨_,J,hs_exact_add_origin p anchor,.inl ec,.inr ⟨rfl,rfl⟩⟩

/-- A unit comparison on all names acts as equality on the
    contact rows. This is the left unit law on every name, even
    one which never appears as an answer. -/
theorem hs_exact_unit_rows (F : X → X → X)
    (keep : ∀ i j k, hs_scale_table (Links (fun x y t => F x y = t)) e o e
      (fun x y t => F x y = t) i j k → F i j = k) :
    let Q := Links (fun i j k => F i j = k)
    ∀ a b, am_mul Q e o e a b ↔ SameRow Q a b := by
  intro Q a b
  refine ⟨?_,hs_exact_name⟩
  intro ab
  have idm (t : X) : am_mul Q e o e t t := hs_exact_name (fun _ => Iff.rfl)
  intro i
  have ai : F b i = F a i := keep b i _ ⟨a,i,F a i,rfl,ab,idm i,idm _⟩
  have ia : F i b = F i a := keep i b _ ⟨i,a,F i a,rfl,idm i,ab,idm _⟩
  constructor
  · rintro (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
    · exact .inl ⟨z,w,ai.trans h,r⟩
    exact .inr ⟨z,w,ia.trans h,r⟩
  rintro (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
  · exact .inl ⟨z,w,ai.symm.trans h,r⟩
  exact .inr ⟨z,w,ia.symm.trans h,r⟩

/-- A coefficient that acts anywhere has its stated value on
    the right unit, uniquely up to names with the same row. -/
theorem hs_exact_right (live : ¬ Origin Q e) (hit : am_mul Q e o c a b) :
    am_mul Q e o c e y ↔ SameRow Q c y := by
  refine ⟨?_,fun row => hs_exact_alias (fun _ => Iff.rfl) row (hs_exact_factor hit)⟩
  rintro (⟨co,yo⟩|⟨H,J,p,ec,ey⟩)
  · exact fun k => (co k).trans (yo k).symm
  have al : Aligned Q c y := (p.1.2.2 ey c).mp
    ((p.1.2.2 ec c).mpr ⟨c,.inl rfl,fun _ => Iff.rfl⟩)
  obtain ⟨u,rfl|none,r⟩ := al
  · exact r
  apply False.elim
  apply live
  intro t et
  obtain ⟨v,tv⟩ := p.2.1.1 t
  exact none ⟨v,p.2.2 ec tv et,(r v).mpr (p.2.2 ey tv et)⟩

/-- Compare the complete ternary graphs of two functions. The
    returned graph has the old unit at the old intersection.
    Neither placements, symmetry of answers nor a zero reading
    is needed. There is no prescribed value of F e e. -/
theorem hs_exact_whole (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (agree : ∀ i j z, hs_scale_table (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ G i j = z) :
    let K := fun i j t => F i j = t
    let Q := Links K
    let e := F o o
    c = e ∧ (∀ i j, G i j = F i j) ∧
    (∀ d, (∀ i j z, hs_scale_table Q e o d K i j z ↔ K i j z) ↔ d = e) ∧
    (∀ d, (∀ i j z, hs_rescale Q e o d K i j z ↔ K i j z) ↔ d = e) ∧
    Origin Q o ∧ (¬ Origin Q e) ∧ (¬ ∀ t, Aligned Q e t) ∧
    (∀ a b, am_mul Q e o e a b ↔ SameRow Q a b) ∧
    (∀ d a b, am_mul Q e o d a b → ∀ y, am_mul Q e o d e y ↔ SameRow Q d y) := by
  intro K Q e
  have force (U : X → X → X) (d : X) (read : U o o = e)
      (h : ∀ i j z, hs_scale_table Q e o d K i j z ↔ U i j = z) : d = e := by
    obtain ⟨_,_,_,_,act,_,_⟩ := (h o o e).mpr read
    have oo := hs_exact_anchor_scale (hs_exact_anchor F left right) act
    exact ((h o o d).mp ⟨o,o,e,rfl,oo,oo,hs_exact_factor act⟩).symm.trans read
  have ce := force G c next agree
  subst c
  have idm (t : X) : am_mul Q e o e t t := hs_exact_name (fun _ => Iff.rfl)
  have same (i j : X) : G i j = F i j :=
    (agree i j _).mp ⟨i,j,F i j,rfl,idm i,idm j,idm _⟩
  have keep (i j z : X) : hs_scale_table Q e o e K i j z → F i j = z :=
    fun h => (same i j).symm.trans ((agree i j z).mp h)
  have law : ∀ i j z, hs_rescale Q e o e K i j z ↔ K i j z := by
    intro i j z
    refine ⟨?_,hs_exact_retain⟩
    rintro ⟨t,old,m⟩
    exact keep i j z ⟨i,j,t,old,idm i,idm j,m⟩
  obtain ⟨_,_,zero,live,_⟩ := hs_exact_directions F F left right many rfl law
  have rows := hs_exact_unit_rows F keep
  refine ⟨rfl,same,?_,hs_exact_function F left ⟨e,law⟩,zero,live,?_,rows,
    fun _ _ _ hit _ => hs_exact_right live hit⟩
  · intro d
    refine ⟨force F d rfl,?_⟩
    rintro rfl i j z
    exact ⟨keep i j z,fun h => ⟨i,j,z,h,idm i,idm j,idm z⟩⟩
  intro flat
  have oe := (rows o e).mp ((hs_exact_collapse zero).mpr flat)
  exact live (fun t h => zero t ((oe t).mpr h))

#print axioms hs_scale_table
#print axioms hs_exact_id
#print axioms hs_exact_name
#print axioms hs_exact_anchor
#print axioms hs_exact_add_origin
#print axioms hs_exact_anchor_scale
#print axioms hs_exact_unit_rows
#print axioms hs_exact_right
#print axioms hs_exact_whole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint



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

/-- A weaker test. Only triples moved by one and the same
    correspondence are compared. Even forward preservation suffices.
    No closure under mixing the witnesses of different triples. -/
theorem hs_exact_coherent (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (acting : ∃ H J, pmv_pair (Links (fun i j z => F i j = z)) H J ∧ H (F o o) c)
    (move : ∀ H J, pmv_pair (Links (fun i j z => F i j = z)) H J → H (F o o) c →
      ∀ i j u v z, H i u → H j v → H (F i j) z → G u v = z) :
    let Q := Links (fun i j z => F i j = z)
    let e := F o o
    c = e ∧ (∀ i j, G i j = F i j) ∧ (¬ ∀ t, Aligned Q e t) ∧
    (∀ a b, SameRow Q a b ↔
      (∀ k, F a k = F b k) ∧ (∀ k, F k a = F k b)) ∧
    (∀ i j z, SameRow Q (F i j) z → F i j = z) := by
  intro Q e
  obtain ⟨H,J,p,ec⟩ := acting
  have p' := hs_exact_add_origin p (hs_exact_anchor F left right)
  have ce : c = F o o :=
    (move _ _ p' (.inl ec) o o o o c (.inr ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩) (.inl ec)).symm.trans next
  subst c
  have same (i j : X) : G i j = F i j := move Eq Eq (hs_exact_id Q) rfl i j i j _ rfl rfl rfl
  have sat := hs_exact_saturate (hs_exact_id Q)
  have names (i j u v z : X) (iu : SameRow Q i u) (jv : SameRow Q j v)
      (tz : SameRow Q (F i j) z) : F u v = z :=
    (same u v).symm.trans (move _ Eq sat ⟨e,rfl,fun _ => Iff.rfl⟩ i j u v z
      ⟨i,rfl,iu⟩ ⟨j,rfl,jv⟩ ⟨_,rfl,tz⟩)
  have refl (i : X) : SameRow Q i i := fun _ => Iff.rfl
  have unique (i j z : X) : SameRow Q (F i j) z → F i j = z := names i j i j z (refl i) (refl j)
  refine ⟨rfl,same,?_,?_,unique⟩
  · intro flat
    have avoid (row : ∀ t, F e t = e) : False := by
      have all (i : X) : Q e i := .inl ⟨e,e,row i,row⟩
      apply many
      intro i
      obtain ⟨t,rfl|none,r⟩ := flat i
      · exact (unique o o i r).symm
      exact (none ⟨o,all o,(r o).mpr (.inr ⟨e,e,left i,row⟩)⟩).elim
    have zero : Origin Q o := by
      rintro j (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
      · have ez : e = z := (left j).symm.trans h
        cases ez
        exact avoid (fun k => (r k).trans ((r o).symm.trans (right e)))
      have ez : e = z := (right j).symm.trans h
      cases ez
      exact avoid (fun k => (r k).trans ((r o).symm.trans (right e)))
    have trial := (hs_exact_trial zero).mp flat
    apply avoid
    intro j
    exact (same e j).symm.trans (move _ _ trial (.inl rfl) o j e j e
      (.inr ⟨rfl,rfl⟩) (.inl rfl) (.inl (left j)))
  intro a b
  constructor
  · intro r
    exact ⟨fun k => (names a k b k _ r (refl k) (refl _)).symm,
      fun k => (names k a k b _ (refl k) r (refl _)).symm⟩
  rintro ⟨first,second⟩ k
  constructor
  · rintro (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
    · exact .inl ⟨z,w,(first k).symm.trans h,r⟩
    exact .inr ⟨z,w,(second k).symm.trans h,r⟩
  rintro (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
  · exact .inl ⟨z,w,(first k).trans h,r⟩
  exact .inr ⟨z,w,(second k).trans h,r⟩

#print axioms hs_exact_coherent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint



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

/-- A two-sided constant entry and exact return on the answers
    alone do not exclude universal alignment with the unit. The
    failure is witnessed by a single motion of a single triple. -/
theorem hs_exact_four :
    ∃ (F : (Bool × Bool) → (Bool × Bool) → (Bool × Bool)) (o e : Bool × Bool),
      let K := fun x y z => F x y = z
      let Q := Links K
      o ≠ e ∧ (∀ y, F o y = e) ∧ (∀ x, F x o = e) ∧ (∀ x y, F x y ≠ o) ∧
      (∀ d, (∀ x y z, hs_rescale Q e o d K x y z ↔ K x y z) ↔ d = e) ∧
      (∀ x, Aligned Q e x) ∧ (¬ hs_rectangle Q e) ∧
      (∃ H, pmv_pair Q H Eq ∧ H e e ∧ H o e ∧ H (F o e) e ∧ F e e ≠ e) ∧
      hs_scale_table Q e o e K e e e ∧ ¬ K e e e := by
  let o := (false,false)
  let e := (false,true)
  let u := (true,false)
  let z := (true,true)
  let F (i j : Bool × Bool) := bif i.1 then (bif i.2 then e else (bif j.1 then z else e))
    else (bif i.2 && (!j.1) && j.2 then z else e)
  let K := fun x y t => F x y = t
  let Q := Links K
  have oe : o ≠ e := fun h => Bool.noConfusion (show false = true from congrArg Prod.snd h)
  have ez : e ≠ z := fun h => Bool.noConfusion (show false = true from congrArg Prod.fst h)
  have oz : o ≠ z := fun h => Bool.noConfusion (show false = true from congrArg Prod.fst h)
  have left (y) : F o y = e := rfl
  have right : ∀ x, F x o = e := by rintro ⟨i,j⟩; cases i <;> cases j <;> rfl
  have casesAll (x : Bool × Bool) : x = o ∨ x = e ∨ x = u ∨ x = z := by
    rcases x with ⟨i,j⟩
    cases i <;> cases j
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    exact .inr (.inr (.inr rfl))
  have two : ∀ x y, F x y = e ∨ F x y = z := by
    rintro ⟨i,j⟩ ⟨a,b⟩
    cases i <;> cases j <;> cases a <;> cases b <;> first | exact .inl rfl | exact .inr rfl
  have no (x y) : F x y ≠ o := fun h =>
    (two x y).elim (fun r => oe (h.symm.trans r)) (fun r => oz (h.symm.trans r))
  have noEdge {x y} (h : F x y = e) : ¬ KernelEdges K x y := by
    rintro ⟨t,w,r,row⟩
    have et : e = t := h.symm.trans r
    cases et
    exact ez ((row o).trans (row e).symm)
  have only (t) (h : Q e t) : t = e := by
    rcases casesAll t with r|r|r|r
    · cases r; exact (h.elim (noEdge rfl) (noEdge rfl)).elim
    · exact r
    · cases r; exact (h.elim (noEdge rfl) (noEdge rfl)).elim
    cases r; exact (h.elim (noEdge rfl) (noEdge rfl)).elim
  have zero : Origin Q o := hs_exact_blank F left right (fun h => ez h.symm)
  have loop : Q e e := .inl ⟨z,e,rfl,fun _ => rfl⟩
  have uz : Q u z := .inl ⟨z,e,rfl,fun _ => rfl⟩
  have zu : Q z u := .inr ⟨z,e,rfl,fun _ => rfl⟩
  have uu : Q u u := .inl ⟨z,e,rfl,fun _ => rfl⟩
  have un : ¬ Q u e := fun h => h.elim (noEdge rfl) (noEdge rfl)
  have zn : ¬ Q z e := fun h => h.elim (noEdge rfl) (noEdge rfl)
  have zz : ¬ Q z z := fun h => h.elim (noEdge rfl) (noEdge rfl)
  have al {t} (miss : ¬ Q t e) : Aligned Q e t := by
    refine ⟨t,.inr ?_,fun _ => Iff.rfl⟩
    rintro ⟨v,ev,tv⟩
    exact miss (only v ev ▸ tv)
  have flat (t) : Aligned Q e t := by
    rcases casesAll t with r|r|r|r <;> cases r
    · exact al (zero _)
    · exact ⟨_,.inl rfl,fun _ => Iff.rfl⟩
    · exact al un
    exact al zn
  have off : ¬ Aligned Q u z := by
    rintro ⟨k,rfl|none,r⟩
    · exact zz ((r z).mp uz)
    exact none ⟨u,uu,(r u).mpr zu⟩
  have fixed (t) (n : ¬ Aligned Q u t) : t = z := by
    rcases casesAll t with r|r|r|r
    · cases r
      exact (n ⟨o,.inr (fun ⟨v,_,ov⟩ => zero v ov),fun _ => Iff.rfl⟩).elim
    · cases r; exact (n (hs_exact_flip (flat u))).elim
    · cases r; exact (n ⟨u,.inl rfl,fun _ => Iff.rfl⟩).elim
    exact r
  have same : ∀ x y t, hs_rescale Q e o e K x y t ↔ K x y t := by
    intro x y t
    refine ⟨?_,hs_exact_retain⟩
    rintro ⟨s,h,⟨eo,_⟩|⟨H,J,p,ee,st⟩⟩
    · exact (zero _ ((eo e).mp loop)).elim
    rcases two x y with r|r
    · have se : s = e := h.symm.trans r
      have et : H e t := se ▸ st
      obtain ⟨v,ev⟩ := p.2.1.1 e
      have ve := only v (p.2.2 ee ev loop)
      have te : Q t e := ve ▸ p.2.2 et ev loop
      exact r.trans (only t (te.elim Or.inr Or.inl)).symm
    have sz : s = z := h.symm.trans r
    have zt : H z t := sz ▸ st
    exact r.trans (fixed t (fun a => off ((p.1.2.2 zt u).mpr a))).symm
  have trial := (hs_exact_trial zero).mp flat
  have bad : F e e ≠ e := fun h => ez h.symm
  have move : am_mul Q e o e o e := (hs_exact_collapse zero).mpr flat
  have one : am_mul Q e o e e e := hs_exact_name (fun _ => Iff.rfl)
  refine ⟨F,o,e,oe,left,right,no,hs_exact_function F left ⟨e,same⟩,flat,?_,
    ⟨_,trial,.inl rfl,.inr ⟨rfl,rfl⟩,.inl rfl,bad⟩,⟨o,e,e,rfl,move,one,one⟩,bad⟩
  intro joint
  have fail := hs_exact_placement F F o e left right (fun h => oe (h o)) rfl same joint
  exact fail.2.2.2.2 flat

#print axioms hs_exact_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint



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

/-- Changing the input of a movement to a name with the same
    row preserves all its forward contacts and directions. -/
theorem hs_exact_input (ab : SameRow Q a b) (m : am_mul Q e o c a z) :
    am_mul Q e o c b z := by
  rcases m with r|⟨H,J,p,ec,az⟩
  · exact .inl r
  let A (i j : X) := ∃ k, SameRow Q i k ∧ H k j
  have old {i j} (h : H i j) : A i j := ⟨i,fun _ => Iff.rfl,h⟩
  refine .inr ⟨A,J,⟨⟨?_,?_,?_⟩,p.2.1,?_⟩,old ec,⟨a,fun t => (ab t).symm,az⟩⟩
  · intro i
    obtain ⟨j,ij⟩ := p.1.1 i
    exact ⟨j,old ij⟩
  · intro j
    obtain ⟨i,ij⟩ := p.1.2.1 j
    exact ⟨i,old ij⟩
  · rintro i j ⟨k,ik,kj⟩ t
    refine Iff.trans ?_ (p.1.2.2 kj t)
    constructor
    · rintro ⟨s,r,si⟩
      exact ⟨s,r,fun u => (si u).trans (ik u)⟩
    rintro ⟨s,r,sk⟩
    exact ⟨s,r,fun u => (sk u).trans (ik u).symm⟩
  rintro i j u v ⟨k,ik,ku⟩ jv ij
  exact p.2.2 ku jv ((ik j).mp ij)

/-- This is the exact criterion for a further relation to survive
    the same comparison, with every argument allowed to move. -/
theorem hs_exact_stable (rows : ∀ a b, am_mul Q e o c a b ↔ SameRow Q a b)
    (R : X → X → X → Prop) :
    (∀ i j k, hs_scale_table Q e o c R i j k ↔ R i j k) ↔
      ∀ i j k x y z, R i j k → SameRow Q i x → SameRow Q j y → SameRow Q k z → R x y z := by
  constructor
  · exact fun keep i j k x y z r a b d =>
      (keep x y z).mp ⟨i,j,k,r,(rows _ _).mpr a,(rows _ _).mpr b,(rows _ _).mpr d⟩
  intro closed i j k
  have fix (t) := (rows t t).mpr (fun _ => Iff.rfl)
  refine ⟨?_,fun h => ⟨i,j,k,h,fix i,fix j,fix k⟩⟩
  rintro ⟨a,b,d,h,ai,bj,dk⟩
  exact closed a b d i j k h ((rows _ _).mp ai) ((rows _ _).mp bj) ((rows _ _).mp dk)

/-- The comparison operation itself has the same return property
    on its outputs, including relations that did not start stable. -/
theorem hs_exact_twice (rows : ∀ a b, am_mul Q e o c a b ↔ SameRow Q a b)
    (R : X → X → X → Prop) :
    ∀ x y z, hs_scale_table Q e o c (hs_scale_table Q e o c R) x y z ↔
      hs_scale_table Q e o c R x y z := by
  apply (hs_exact_stable rows _).mpr
  rintro i j k x y z ⟨a,b,d,h,u,v,w⟩ ix jy kz
  exact ⟨a,b,d,h,hs_exact_alias (fun _ => Iff.rfl) ix u,
    hs_exact_alias (fun _ => Iff.rfl) jy v,hs_exact_alias (fun _ => Iff.rfl) kz w⟩

/-- Transport the internal multiplication through pointwise
    agreement. This also transports the quantified motions. -/
theorem hs_exact_rebuild {P : X → X → Prop} (eq : ∀ i j, Q i j ↔ P i j) :
    am_mul Q e o c x y → am_mul P e o c x y := by
  have row (i j) : SameRow Q i j ↔ SameRow P i j := by
    exact ⟨fun r t => (eq i t).symm.trans ((r t).trans (eq j t)),
      fun r t => (eq i t).trans ((r t).trans (eq j t).symm)⟩
  have al (i j) : Aligned Q i j ↔ Aligned P i j := by
    constructor
    · rintro ⟨k,rfl|none,r⟩
      · exact ⟨_,.inl rfl,(row _ _).mp r⟩
      exact ⟨k,.inr (fun ⟨t,it,kt⟩ => none ⟨t,(eq _ _).mpr it,(eq _ _).mpr kt⟩),(row _ _).mp r⟩
    rintro ⟨k,rfl|none,r⟩
    · exact ⟨_,.inl rfl,(row _ _).mpr r⟩
    exact ⟨k,.inr (fun ⟨t,it,kt⟩ => none ⟨t,(eq _ _).mp it,(eq _ _).mp kt⟩),(row _ _).mpr r⟩
  have line {H} (p : LineMotion Q H) : LineMotion P H :=
    ⟨p.1,p.2.1,fun {i j} h k => (al k i).symm.trans ((p.2.2 h k).trans (al k j))⟩
  rintro (⟨co,yo⟩|⟨H,J,p,ec,xy⟩)
  · exact .inl ⟨(row _ _).mp co,(row _ _).mp yo⟩
  exact .inr ⟨H,J,⟨line p.1,line p.2.1,
    fun {_ _ _ _} h j q => (eq _ _).mp (p.2.2 h j ((eq _ _).mpr q))⟩,ec,xy⟩

/-- Recover the action again from the new table. The old
    multiplication relation, subjected to precisely the same
    comparison as the kernel, gives that recovered action.
    Equality throughout is pointwise. -/
theorem hs_exact_recover (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (agree : ∀ i j z, hs_scale_table (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ G i j = z) :
    let K := fun i j t => F i j = t
    let Q := Links K
    let e := F o o
    let P := Links (fun i j t => G i j = t)
    (∀ x y, Q x y ↔ P x y) ∧
    (∀ i j k, am_mul Q e o i j k ↔ am_mul P (G o o) o i j k) ∧
    (∀ i j k, hs_scale_table Q e o c (am_mul Q e o) i j k ↔ am_mul P (G o o) o i j k) ∧
    (∀ R i j k, hs_scale_table Q e o c (hs_scale_table Q e o c R) i j k ↔
      hs_scale_table Q e o c R i j k) := by
  intro K Q e P
  obtain ⟨ce,same,_,_,_,_,_,rows,_⟩ := hs_exact_whole F G o c left right many next agree
  subst c
  have edge (i j) : KernelEdges K i j ↔ KernelEdges (fun x y t => G x y = t) i j :=
    ⟨fun ⟨t,w,h,r⟩ => ⟨t,w,(same i j).trans h,fun k => (same t k).trans (r k)⟩,
     fun ⟨t,w,h,r⟩ => ⟨t,w,(same i j).symm.trans h,fun k => (same t k).symm.trans (r k)⟩⟩
  have contact (i j) : Q i j ↔ P i j := by
    constructor
    · exact fun h => h.elim (fun r => .inl ((edge i j).mp r)) (fun r => .inr ((edge j i).mp r))
    exact fun h => h.elim (fun r => .inl ((edge i j).mpr r)) (fun r => .inr ((edge j i).mpr r))
  have mul (i j k) : am_mul Q e o i j k ↔ am_mul P (G o o) o i j k := by
    have go (t) (te : t = e) : am_mul Q e o i j k ↔ am_mul P t o i j k := by
      cases te
      exact ⟨hs_exact_rebuild contact,hs_exact_rebuild (fun x y => (contact x y).symm)⟩
    exact go _ next
  have back := (hs_exact_stable rows (am_mul Q e o)).mpr
    (fun _ _ _ _ _ _ m ix jy kz => hs_exact_alias ix kz (hs_exact_input jy m))
  exact ⟨contact,mul,fun i j k => (back i j k).trans (mul i j k),hs_exact_twice rows⟩

/-- With answer-only comparison the remaining issue can be
    read as one proposition of the recovered multiplication table.
    Does rescaling that table introduce the false answer o · e = e? -/
theorem hs_exact_probe (zero : Origin Q o) (live : ¬ Origin Q e) :
    (¬ am_mul Q e o o e e) ∧
    ((hs_rescale Q e o e (am_mul Q e o) o e e ↔ am_mul Q e o o e e) ↔
      ¬ ∀ t, Aligned Q e t) := by
  have oe : am_mul Q e o o e o := .inl ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  have right := hs_exact_right (y := e) live oe
  have no : ¬ am_mul Q e o o e e :=
    fun m => live (fun t h => zero t ((right.mp m t).mpr h))
  refine ⟨no,⟨fun agree flat => no (agree.mp ⟨o,oe,(hs_exact_collapse zero).mpr flat⟩),?_⟩⟩
  intro off
  refine ⟨?_,hs_exact_retain⟩
  rintro ⟨t,h,m⟩
  have ot := (hs_exact_right live oe).mp h
  exact (off ((hs_exact_collapse zero).mp (hs_exact_input (fun i => (ot i).symm) m))).elim

/-- Apply the one-cell test at the actual returning coefficient
    of an answer-only comparison. Both directions are constructive. -/
theorem hs_exact_probe_iff (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (agree : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ G i j = z) :
    let Q := Links (fun i j t => F i j = t)
    let e := F o o
    let M := am_mul Q e o
    (¬ M o e e) ∧ ((hs_rescale Q e o c M o e e ↔ M o e e) ↔
      ¬ ∀ t, Aligned Q e t) := by
  intro Q e M
  obtain ⟨ce,_,zero,live,_⟩ := hs_exact_directions F G left right many next agree
  subst c
  exact hs_exact_probe zero live

#print axioms hs_exact_input
#print axioms hs_exact_stable
#print axioms hs_exact_twice
#print axioms hs_exact_rebuild
#print axioms hs_exact_recover
#print axioms hs_exact_probe
#print axioms hs_exact_probe_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint


namespace Concise.NativeIncidencePlane

variable {X : Type}

def Same (P : X → X → Prop) (e x y : X) : Prop :=
  ∀ w, Radial P e w → (P x w ↔ P y w)

#print axioms Same

end Concise.NativeIncidencePlane

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile

open Concise.NativeIncidencePlane (Origin Same)

variable {X : Type}

structure ProbeSum (Q : X → X → Prop) (T : X → X → X → Prop) : Prop where
  total : ∀ x y, ∃ z, T x y z
  zero : ∀ {o}, Origin Q o → ∀ x, T o x x ∧ T x o x
  compatible : ∀ {k x u y v z w}, ¬ Origin Q k → Same Q k x u → Same Q k y v →
    T x y z → T u v w → Same Q k z w

#print axioms ProbeSum

end Concise.NativeIncidenceDiagram.LocalBook.Profile

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile

variable {X : Type}

def IntrinsicSum (Q : X → X → Prop) (x y z : X) :=
  ∃ T, ProbeSum Q T ∧ T x y z

#print axioms IntrinsicSum

end Concise.NativeIncidenceDiagram.LocalBook.Profile

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

variable {X : Type}

def ac_recip (Q : X → X → Prop) (e o a z : X) :=
  (SameRow Q a o ∧ SameRow Q z o) ∨ am_mul Q e o a z e

#print axioms ac_recip

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

variable {X : Type}

def ls_inverse (Q : X → X → Prop) (e a b : X) :=
  ∃ H J, pmv_pair Q H J ∧ H e a ∧ H b e

#print axioms ls_inverse

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

variable {X : Type}

def sc_pair (Q M N : X → X → Prop) :=
  LineMotion Q M ∧ LineMotion Q N ∧
  ∀ {x y u v}, M x u → N y v → (Q x y ↔ Q u v)

#print axioms sc_pair

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

open Concise.NativeIncidencePlane (Radial)

variable {X : Type}

def sx_quiet (Q : X → X → Prop) (e x : X) :=
  ∀ t, Radial Q e t → ¬ Q x t

#print axioms sx_quiet

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

open Concise.NativeIncidenceDiagram.LocalBook.Profile

open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type}

def hs_mate (K : X → X → X → Prop) (x y z : X) :=
  ∃ i j v t, ConstantRow K j i ∧ IntrinsicSum (Links K) x v j ∧
    K v y t ∧ ac_recip (Links K) i j t z

#print axioms hs_mate

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint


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

variable {H J A B : X → X → Prop}

/-- Paired preservation of the actual readings reflects contact.
    A contact can have either orientation, so use the swapped pair
    for the second orientation. -/
theorem hs_exact_reflection
    (keep : ∀ H J, pmv_pair (Links K) H J → ∀ x y a b, H x a → J y b →
      ∀ z, K a b z ↔ K x y z) (p : pmv_pair (Links K) H J) :
    sc_pair (Links K) H J := by
  have swap : pmv_pair (Links K) J H :=
    ⟨p.2.1,p.1,fun {_ _ _ _} r s h => (p.2.2 s r (h.elim Or.inr Or.inl)).elim Or.inr Or.inl⟩
  refine ⟨p.1,p.2.1,?_⟩
  intro x y a b h j
  refine ⟨p.2.2 h j,?_⟩
  rintro (⟨z,w,r,c⟩|⟨z,w,r,c⟩)
  · exact .inl ⟨z,w,(keep _ _ p x y a b h j z).mp r,c⟩
  exact .inr ⟨z,w,(keep _ _ swap y x b a j h z).mp r,c⟩

theorem hs_exact_reverse (p : sc_pair Q H J) :
    pmv_pair Q (fun x y => H y x) (fun x y => J y x) :=
  ⟨⟨p.1.2.1,p.1.1,fun {_ _} h k => (p.1.2.2 h k).symm⟩,
   ⟨p.2.1.2.1,p.2.1.1,fun {_ _} h k => (p.2.1.2.2 h k).symm⟩,
   fun {_ _ _ _} h j => (p.2.2 h j).mpr⟩

/-- Pull a common output back along the second pair. The composite
    fixes the unit even if the original witnesses differed. -/
theorem hs_exact_cancel_input (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (unit : ∀ x y, am_mul Q e o e x y ↔ SameRow Q x y) (nz : ¬ SameRow Q a o)
    (h : am_mul Q e o a x z) (g : am_mul Q e o a y z) : SameRow Q x y := by
  obtain ⟨H,J,p,ea,xz⟩ := h.resolve_left (fun r => nz r.1)
  obtain ⟨A,B,q,ea',yz⟩ := g.resolve_left (fun r => nz r.1)
  let join (V W : X → X → Prop) (i j : X) := ∃ t, V i t ∧ W t j
  have chain {V W} (v : LineMotion Q V) (w : LineMotion Q W) : LineMotion Q (join V W) := by
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨t,it⟩ := v.1 i
      obtain ⟨j,tj⟩ := w.1 t
      exact ⟨j,t,it,tj⟩
    · intro j
      obtain ⟨t,tj⟩ := w.2.1 j
      obtain ⟨i,it⟩ := v.2.1 t
      exact ⟨i,t,it,tj⟩
    rintro _ _ ⟨t,it,tj⟩ k
    exact (v.2.2 it k).trans (w.2.2 tj k)
  have rev := hs_exact_reverse (reflect A B q)
  have both : pmv_pair Q (join H (fun i j => A j i)) (join J (fun i j => B j i)) := by
    refine ⟨chain p.1 rev.1,chain p.2.1 rev.2.1,?_⟩
    rintro _ _ _ _ ⟨_,h,r⟩ ⟨_,j,s⟩ hit
    exact rev.2.2 r s (p.2.2 h j hit)
  exact (unit x y).mp (.inr ⟨_,_,both,⟨a,ea,ea'⟩,⟨z,xz,yz⟩⟩)

/-- Reversing a pair supplies both products with the same unit.
    No decision about the zero rows is used. -/
theorem hs_exact_reciprocal (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e) (ab : am_mul Q e o a b e) :
    ¬ SameRow Q a o ∧ ls_inverse Q e a b ∧ am_mul Q e o b a e := by
  have ne : ¬ SameRow Q e o := fun r => live (fun i h => zero i ((r i).mp h))
  obtain ⟨H,J,p,ea,be⟩ := ab.resolve_left (fun r => ne r.2)
  have rev := hs_exact_reverse (reflect H J p)
  have nz : ¬ SameRow Q a o := by
    intro ao
    apply live
    intro k ek
    obtain ⟨t,kt⟩ := p.2.1.1 k
    exact zero t ((ao t).mp (p.2.2 ea kt ek))
  exact ⟨nz,⟨_,_,p,ea,be⟩,.inr ⟨_,_,rev,be,ea⟩⟩

/-- A reciprocal reverses the action on every name. To compare a
    different witness of a, first find its preimage of e. -/
theorem hs_exact_undo (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e)
    (unit : ∀ x y, am_mul Q e o e x y ↔ SameRow Q x y)
    (ab : am_mul Q e o a b e) (ax : am_mul Q e o a x y) : am_mul Q e o b y x := by
  have nz := (hs_exact_reciprocal reflect zero live ab).1
  obtain ⟨H,J,p,ea,xy⟩ := ax.resolve_left (fun r => nz r.1)
  obtain ⟨t,te⟩ := p.1.2.1 e
  have tb := hs_exact_cancel_input reflect unit nz (.inr ⟨H,J,p,ea,te⟩) ab
  exact hs_exact_alias tb (fun _ => Iff.rfl)
    (.inr ⟨_,_,hs_exact_reverse (reflect H J p),te,xy⟩)

theorem hs_exact_roundtrip (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e)
    (unit : ∀ x y, am_mul Q e o e x y ↔ SameRow Q x y)
    (ab : am_mul Q e o a b e) (x z : X) :
    (∃ y, am_mul Q e o a x y ∧ am_mul Q e o b y z) ↔ SameRow Q x z := by
  obtain ⟨nz,⟨H,J,p,ea,_⟩,ba⟩ := hs_exact_reciprocal reflect zero live ab
  constructor
  · rintro ⟨y,ax,by'⟩
    exact hs_exact_cancel_input reflect unit nz ax (hs_exact_undo reflect zero live unit ba by')
  intro xz
  obtain ⟨y,xy⟩ := p.1.1 x
  have ax : am_mul Q e o a x y := .inr ⟨H,J,p,ea,xy⟩
  exact ⟨y,ax,hs_exact_alias (fun _ => Iff.rfl) xz (hs_exact_undo reflect zero live unit ab ax)⟩

/-- The domain of inversion is read from the action itself. This
    does not require a global action on an assumed scalar axis. -/
theorem hs_exact_active (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e)
    (unit : ∀ x y, am_mul Q e o e x y ↔ SameRow Q x y)
    (a : X) (nz : ¬ SameRow Q a o) (act : ∃ x y, am_mul Q e o a x y) :
    ∃ b, ¬ SameRow Q b o ∧ ls_inverse Q e a b ∧
      am_mul Q e o a b e ∧ am_mul Q e o b a e ∧
      (∀ t, ac_recip Q e o a t ↔ SameRow Q t b) ∧
      (∀ t, am_mul Q e o t a e ↔ SameRow Q t b) ∧
      (∀ x z, (∃ y, am_mul Q e o a x y ∧ am_mul Q e o b y z) ↔ SameRow Q x z) ∧
      ∀ x z, (∃ y, am_mul Q e o b x y ∧ am_mul Q e o a y z) ↔ SameRow Q x z := by
  obtain ⟨_,_,h⟩ := act
  obtain ⟨H,J,p,ea,_⟩ := h.resolve_left (fun r => nz r.1)
  obtain ⟨b,be⟩ := p.1.2.1 e
  have ab : am_mul Q e o a b e := .inr ⟨H,J,p,ea,be⟩
  obtain ⟨_,inv,ba⟩ := hs_exact_reciprocal reflect zero live ab
  have nb := (hs_exact_reciprocal reflect zero live ba).1
  refine ⟨b,nb,inv,ab,ba,?_,?_,hs_exact_roundtrip reflect zero live unit ab,
    hs_exact_roundtrip reflect zero live unit ba⟩
  · intro t
    exact ⟨fun r => hs_exact_cancel_input reflect unit nz (r.resolve_left (fun s => nz s.1)) ab,
      fun tb => .inr (hs_exact_input (fun k => (tb k).symm) ab)⟩
  intro t
  exact ⟨fun ta => hs_exact_cancel_input reflect unit nz
      (hs_exact_reciprocal reflect zero live ta).2.2 ab,
    fun tb => hs_exact_alias (fun k => (tb k).symm) (fun _ => Iff.rfl) ba⟩

/-- Use only the original and returned graphs, exact comparison
    on all slots, and invariance of readings under paired movements.
    The inverse itself and both round trips are conclusions. -/
theorem hs_exact_invert (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (agree : ∀ i j z, hs_scale_table (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ G i j = z)
    (keep : ∀ H J, pmv_pair (Links (fun i j t => F i j = t)) H J →
      ∀ x y u v, H x u → J y v → G u v = F x y) :
    let Q := Links (fun i j t => F i j = t)
    let e := F o o
    (∀ H J, pmv_pair Q H J → sc_pair Q H J) ∧
    ∀ a, ¬ SameRow Q a o → (∃ x y, am_mul Q e o a x y) →
    ∃ b, ¬ SameRow Q b o ∧ ls_inverse Q e a b ∧
      am_mul Q e o a b e ∧ am_mul Q e o b a e ∧
      (∀ t, ac_recip Q e o a t ↔ SameRow Q t b) ∧
      (∀ t, am_mul Q e o t a e ↔ SameRow Q t b) ∧
      (∀ x z, (∃ y, am_mul Q e o a x y ∧ am_mul Q e o b y z) ↔ SameRow Q x z) ∧
      ∀ x z, (∃ y, am_mul Q e o b x y ∧ am_mul Q e o a y z) ↔ SameRow Q x z := by
  intro Q e
  obtain ⟨_,same,_,_,zero,live,_,rows,_⟩ := hs_exact_whole F G o c left right many next agree
  have reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J := by
    intro H J p
    refine hs_exact_reflection (K := fun i j t => F i j = t) ?_ p
    intro A B r x y a b h j t
    have eq := (same a b).symm.trans (keep A B r x y a b h j)
    exact ⟨fun m => eq.symm.trans m,fun m => eq.trans m⟩
  exact ⟨reflect,hs_exact_active reflect zero live rows⟩

#print axioms hs_exact_reflection
#print axioms hs_exact_reverse
#print axioms hs_exact_cancel_input
#print axioms hs_exact_reciprocal
#print axioms hs_exact_undo
#print axioms hs_exact_roundtrip
#print axioms hs_exact_active
#print axioms hs_exact_invert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint



set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

variable {k r s t i j w : X}

/-- Two points touching the same probe agree on every comparison
    along that radius. A second such comparison would give the
    two directions a common contact. -/
theorem hs_exact_radial (sym : ∀ a b, Q a b → Q b a)
    (h : Q x k) (g : Q y k) : Same Q k x y := by
  rintro t (rfl|none)
  · exact ⟨fun _ => g,fun _ => h⟩
  exact ⟨fun hit => (none ⟨x,sym _ _ h,sym _ _ hit⟩).elim,
         fun hit => (none ⟨y,sym _ _ g,sym _ _ hit⟩).elim⟩

/-- The sum predicate already allows the opposite order. This
    uses the witnessing relation with its arguments exchanged. -/
theorem hs_exact_swap (p : ProbeSum Q K) :
    ProbeSum Q (fun a b d => K b a d) :=
  ⟨fun a b => p.total b a,fun h t => ⟨(p.zero h t).2,(p.zero h t).1⟩,
    fun h a b r s => p.compatible h b a r s⟩

/-- In a calibrated table a returned zero from the opposite face
    forces the sum witness to end at a blank index. Constant rows
    themselves need not have been assumed unique or blank. -/
theorem hs_exact_mate_zero (F : X → X → X)
    (left : ∀ y, F o y = e) (right : ∀ x, F x o = e)
    (many : ¬ ∀ t, t = e)
    (scale : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) e o e
      (fun x y t => F x y = t) i j z ↔ F i j = z)
    (off : ¬ ∀ t, Aligned (Links (fun x y z => F x y = z)) e t)
    (hit : hs_mate (fun x y t => F x y = t) x r o) :
    let K := fun a b d => F a b = d
    ∃ j v T, ConstantRow K j e ∧ Origin (Links K) j ∧ ProbeSum (Links K) T ∧ T x v j ∧
      ∃ b, K v r b ∧ ac_recip (Links K) e j b o := by
  intro K
  obtain ⟨_,_,zero,_,_⟩ := hs_exact_directions F F left right many (left o) scale
  obtain ⟨i,j,v,t,row,⟨T,p,h⟩,val,inv⟩ := hit
  have ie : i = e := (row o).symm.trans (right j)
  subst i
  refine ⟨j,v,T,row,?_,p,h,t,val,inv⟩
  rcases inv with ⟨_,oj⟩|⟨_,ej⟩|⟨H,J,m,_,oe⟩
  · exact fun a edge => zero a ((oj a).mpr edge)
  · have eq : e = j := (left o).symm.trans (hs_exact_closed (K := K) scale (x := o) (y := o) (left o) ej)
    have bad := hs_exact_index F left right many scale
    exact (bad e (eq.symm ▸ row)).elim
  apply False.elim
  apply off
  intro a
  have al : Aligned (Links K) a o :=
    ⟨o,.inr (fun ⟨b,_,ob⟩ => zero b ob),fun _ => Iff.rfl⟩
  exact hs_exact_flip ((m.1.2.2 oe a).mp al)

/-- Simultaneous restrictions on the two tables. The primary
    graph distinguishes two points at t but they agree along k.
    If the mate returns zero at x and separates zero from the
    unit in column t, the sum witness constructs a live point
    perpendicular to k in the project's radial sense. -/
theorem hs_exact_transverse (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (agree : ∀ i j z, hs_scale_table (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ G i j = z) :
    let K := fun a b d => F a b = d
    let Q := Links K
    let e := F o o
    ∀ k x y t r, (¬ Origin Q k) → Same Q k x y →
      F x t = o → F y t = e → hs_mate K x r o →
      (∀ v, hs_mate K v t o → hs_mate K v t e → False) →
      ∃ w, ¬ Origin Q w ∧ sx_quiet Q k w := by
  intro K Q e k x y t r live along xo ye hit separate
  obtain ⟨_,_,whole,law,zero,_,off,rows,_⟩ := hs_exact_whole F G o c left right many next agree
  obtain ⟨j,v,T,row,blank,p,h,_⟩ :=
    hs_exact_mate_zero F left right many ((law e).mpr rfl) off hit
  obtain ⟨w,m⟩ := p.total y v
  have eq : Same Q k j w := p.compatible live along (fun _ _ => Iff.rfl) h m
  refine ⟨w,?_,fun a ka wa => blank a ((eq a ka).mpr wa)⟩
  intro dead
  have ow : SameRow Q o w := fun a =>
    ⟨fun r => (zero a r).elim,fun r => (dead a r).elim⟩
  have oj : SameRow Q o j := fun a =>
    ⟨fun r => (zero a r).elim,fun r => (blank a r).elim⟩
  have col : ConstantRow K w e := by
    intro a
    exact ((whole e).mpr rfl w a e).mp
      ⟨o,a,e,left a,(rows _ _).mpr ow,hs_exact_name (fun _ => Iff.rfl),hs_exact_name (fun _ => Iff.rfl)⟩
  exact separate v
    ⟨e,j,x,o,row,⟨_,hs_exact_swap p,h⟩,xo,.inl ⟨oj,oj⟩⟩
    ⟨e,w,y,e,col,⟨_,hs_exact_swap p,m⟩,ye,.inr (hs_exact_name (fun _ => Iff.rfl))⟩

/-- If every live probe distinguishes blank from live, the
    operation sending all live pairs to any one chosen name satisfies
    the definition of an admissible probe sum. The only decision
    needed here is whether an individual point is blank. -/
theorem hs_exact_flat_sum (split : ∀ t, Origin Q t ∨ ¬ Origin Q t)
    (detect : ∀ k, ¬ Origin Q k → ∀ x, sx_quiet Q k x → Origin Q x)
    (hx : ¬ Origin Q x) (hy : ¬ Origin Q y) : IntrinsicSum Q x y o := by
  let T (i j z : X) := (Origin Q i ∧ z = j) ∨ (Origin Q j ∧ z = i) ∨
    (¬ Origin Q i ∧ ¬ Origin Q j ∧ z = o)
  have status {k i j} (live : ¬ Origin Q k) (s : Same Q k i j) : Origin Q i ↔ Origin Q j :=
    ⟨fun h => detect k live j (fun t r edge => h t ((s t r).mpr edge)),
      fun h => detect k live i (fun t r edge => h t ((s t r).mp edge))⟩
  have pass {k i u j v z w a} (live : ¬ Origin Q k) (s : Same Q k i u) (r : Same Q k j v)
      (h : T i j z) (g : T u v w) (ka : Radial Q k a) (hit : Q z a) : Q w a := by
    have f := status live s
    have l := status live r
    rcases h with ⟨b,rfl⟩|⟨b,rfl⟩|⟨n,m,rfl⟩
    · rcases g with ⟨_,rfl⟩|⟨d,_⟩|⟨n,_,_⟩
      · exact (r a ka).mp hit
      · exact ((l.mpr d) a hit).elim
      exact (n (f.mp b)).elim
    · rcases g with ⟨d,_⟩|⟨_,rfl⟩|⟨_,m,_⟩
      · exact ((f.mpr d) a hit).elim
      · exact (s a ka).mp hit
      exact (m (l.mp b)).elim
    rcases g with ⟨b,_⟩|⟨b,_⟩|⟨_,_,rfl⟩
    · exact (n (f.mpr b)).elim
    · exact (m (l.mpr b)).elim
    exact hit
  refine ⟨T,⟨?_,fun h _ => ⟨.inl ⟨h,rfl⟩,.inr (.inl ⟨h,rfl⟩)⟩,?_⟩,.inr (.inr ⟨hx,hy,rfl⟩)⟩
  · intro i j
    rcases split i with a|a
    · exact ⟨j,.inl ⟨a,rfl⟩⟩
    rcases split j with b|b
    · exact ⟨i,.inr (.inl ⟨b,rfl⟩)⟩
    exact ⟨o,.inr (.inr ⟨a,b,rfl⟩)⟩
  intro k i u j v z w live s r h g t kt
  exact ⟨pass live s r h g kt,pass live (fun a b => (s a b).symm)
    (fun a b => (r a b).symm) g h kt⟩

/-- In this case a column distinguishing zero from one makes
    the other face ambiguous at every live first argument. -/
theorem hs_exact_ambiguous (unit : ConstantRow K o e)
    (split : ∀ i, Origin (Links K) i ∨ ¬ Origin (Links K) i)
    (detect : ∀ k, ¬ Origin (Links K) k → ∀ i, sx_quiet (Links K) k i → Origin (Links K) i)
    (aLive : ¬ Origin (Links K) a) (bLive : ¬ Origin (Links K) b)
    (first : K a t o) (second : K b t e) (x : X) (live : ¬ Origin (Links K) x) :
    hs_mate K x t o ∧ hs_mate K x t e :=
  ⟨⟨e,o,a,o,unit,hs_exact_flat_sum split detect live aLive,first,
      .inl ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩⟩,
    ⟨e,o,b,e,unit,hs_exact_flat_sum split detect live bLive,second,
      .inr (hs_exact_name (fun _ => Iff.rfl))⟩⟩

#print axioms hs_exact_radial
#print axioms hs_exact_swap
#print axioms hs_exact_mate_zero
#print axioms hs_exact_transverse
#print axioms hs_exact_flat_sum
#print axioms hs_exact_ambiguous
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint



set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

variable {k r s t i j w : X}

/-- If no live perpendicular exists, a constant index occurring
    as an answer must be blank. Otherwise an admissible sum can be
    made to end at that very index, giving conflicting mate values. -/
theorem hs_exact_constant_hit (F : X → X → X) (left : ∀ t, F o t = e)
    (right : ∀ t, F t o = e)
    (zero : Origin (Links (fun x y t => F x y = t)) o)
    (scale : ∀ x y z, hs_rescale (Links (fun x y t => F x y = t)) e o e
      (fun x y t => F x y = t) x y z ↔ F x y = z)
    (split : ∀ t, Origin (Links (fun x y z => F x y = z)) t ∨
      ¬ Origin (Links (fun x y z => F x y = z)) t)
    (detect : ∀ k, ¬ Origin (Links (fun x y t => F x y = t)) k →
      ∀ x, sx_quiet (Links (fun x y t => F x y = t)) k x →
        Origin (Links (fun x y t => F x y = t)) x)
    (unique : ∀ x y i j, hs_mate (fun x y t => F x y = t) x y i →
      hs_mate (fun x y t => F x y = t) x y j → i = j)
    (edge : KernelEdges (fun x y t => F x y = t) x y) :
    F x y = o ∧ ∀ w, Origin (Links (fun i j t => F i j = t)) w → w = o := by
  let K := fun i j t => F i j = t
  let Q := Links K
  have active : ¬ Origin Q x := fun h => h y (.inl edge)
  obtain ⟨j,i,h,r⟩ := edge
  have one : i = e := (r o).symm.trans (right j)
  subst i
  have blank : Origin Q j := by
    intro a ja
    have alive : ¬ Origin Q j := fun b => b a ja
    have first : hs_mate K x y j :=
      ⟨e,j,x,j,r,hs_exact_flat_sum split detect active active,h,
        .inl ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩⟩
    have second : hs_mate K x y e :=
      ⟨e,j,j,e,r,hs_exact_flat_sum split detect active alive,r y,
        .inr (hs_exact_name (fun _ => Iff.rfl))⟩
    have je := unique x y j e first second
    exact zero x (.inl ⟨j,e,(left x).trans je.symm,r⟩)
  have transfer (w) (b : Origin Q w) : F x y = w :=
    hs_exact_closed (K := K) scale (x := x) (y := y) h
      (fun a => ⟨fun q => (blank a q).elim,fun q => (b a q).elim⟩)
  exact ⟨transfer o zero,fun w b => (transfer w b).symm.trans (transfer o zero)⟩

/-- A universal column of the mate makes zero readings of the
    original table independent of the live first argument.
    The very sum that witnessed the old result supplies the new one. -/
theorem hs_exact_zero_column (F G : X → X → X) (o e t : X)
    (left : ∀ x, G o x = e) (right : ∀ x, G x o = e)
    (many : ¬ ∀ x, x = e)
    (law : ∀ x y z, hs_rescale (Links (fun i j k => G i j = k)) e o e
      (fun i j k => G i j = k) x y z ↔ G x y = z)
    (off : ¬ ∀ z, Aligned (Links (fun i j k => G i j = k)) e z)
    (back : ∀ x y z, hs_mate (fun i j k => G i j = k) x y z ↔ F x y = z)
    (solo : ∀ x, Origin Q x → x = o)
    (col : ∀ x, ¬ Origin Q x → G x t = o)
    (nx : ¬ Origin Q x) (nu : ¬ Origin Q u) (hit : F x y = o) : F u y = o := by
  let L := fun i j k => G i j = k
  let P := Links L
  have touch (i) (h : ¬ Origin Q i) : P i t := .inl ⟨o,e,col i h,left⟩
  have xt := touch x nx
  have ut := touch u nu
  have live : ¬ Origin P t := fun h => h x (xt.elim Or.inr Or.inl)
  obtain ⟨j,v,T,_,blank,p,xv,b,val,inv⟩ := hs_exact_mate_zero G left right many law off
    ((back x y o).mpr hit)
  have change {A : X → X → X → Prop} {s a : X} (sum : ProbeSum P A)
      (h : A x a s) (empty : Origin P s) : A u a o := by
    obtain ⟨w,m⟩ := sum.total u a
    have xu : Same P t x u := hs_exact_radial (fun _ _ r => r.elim Or.inr Or.inl) xt ut
    have same : Same P t s w := sum.compatible live xu (fun _ _ => Iff.rfl) h m
    have wo : w = o := solo w (fun i wi =>
      empty t ((same t (.inl rfl)).mpr (touch w (fun r => r i wi))))
    exact wo ▸ m
  apply (back u y o).mp
  refine ⟨e,o,v,b,left,⟨T,p,change p xv blank⟩,val,?_⟩
  rcases inv with ⟨bs,os⟩|⟨bs,os⟩|q
  · exact .inl ⟨fun k => (bs k).trans (os k).symm,fun _ => Iff.rfl⟩
  · have zo := (hs_exact_directions G G left right many (left o) law).2.2.1
    have jo : SameRow P j o := fun i =>
      ⟨fun q => (blank i q).elim,fun q => (zo i q).elim⟩
    exact .inr (.inl ⟨fun k => (bs k).trans (jo k),fun k => (os k).trans (jo k)⟩)
  exact .inr (.inr q)

/-- A single saturated contact column meets every live row.
    If the radial probes all detect the blank and contacts are
    decidable, all live rows must then be equal. -/
theorem hs_exact_saturated (sym : ∀ i j, Q i j → Q j i)
    (live : ¬ Origin Q e) (split : ∀ x, Origin Q x ∨ ¬ Origin Q x)
    (test : ∀ a b, Q a b ∨ ¬ Q a b)
    (detect : ∀ k, ¬ Origin Q k → ∀ x, sx_quiet Q k x → Origin Q x)
    (col : ∀ i, ¬ Origin Q i → Q i t) : ∀ i, Aligned Q e i := by
  have full {a b} (ha : ¬ Origin Q a) (hb : ¬ Origin Q b) : Q a b := by
    rcases test a b with h|h
    · exact h
    apply False.elim
    apply ha
    apply detect b hb
    rintro k (rfl|none) ak
    · exact h ak
    exact none ⟨t,col b hb,col k (fun dead => dead a (sym _ _ ak))⟩
  intro i
  rcases split i with z|n
  · exact ⟨i,.inr (fun ⟨k,_,ik⟩ => z k ik),fun _ => Iff.rfl⟩
  refine ⟨e,.inl rfl,?_⟩
  exact fun k => ⟨fun ek => full n (fun z => z e (sym _ _ ek)),
    fun ik => full live (fun z => z i (sym _ _ ik))⟩

/-- Orthogonality cannot be empty on mutually reconstructed faces.
    The hypothesis about deciding a blank is local to the first face.
    No split on arbitrary propositions, inverse, joint placements or
    coordinate frame is used. The conclusion is double negated. -/
theorem hs_exact_orthogonal (F G : X → X → X) (o e : X)
    (left : ∀ y, F o y = e) (right : ∀ x, F x o = e)
    (otherL : ∀ y, G o y = e) (otherR : ∀ x, G x o = e)
    (many : ¬ ∀ t, t = e)
    (first : ∀ i j z, hs_scale_table (Links (fun x y t => F x y = t)) e o e
      (fun x y t => F x y = t) i j z ↔ F i j = z)
    (second : ∀ i j z, hs_scale_table (Links (fun x y t => G x y = t)) e o e
      (fun x y t => G x y = t) i j z ↔ G i j = z)
    (forth : ∀ i j z, hs_mate (fun x y t => F x y = t) i j z ↔ G i j = z)
    (back : ∀ i j z, hs_mate (fun x y t => G x y = t) i j z ↔ F i j = z) :
    let Q := Links (fun x y t => F x y = t)
    (∀ x, Origin Q x ∨ ¬ Origin Q x) →
      ¬ ¬ ∃ k x, ¬ Origin Q k ∧ ¬ Origin Q x ∧ sx_quiet Q k x := by
  intro Q split none
  let K := fun i j t => F i j = t
  have detect (k) (h : ¬ Origin Q k) (x) (q : sx_quiet Q k x) : Origin Q x :=
    fun i xi => none ⟨k,x,h,fun z => z i xi,q⟩
  have ee : e = F o o := (left o).symm
  subst e
  obtain ⟨_,_,_,law,zero,live,off,rows,_⟩ :=
    hs_exact_whole F F o (F o o) left right many rfl first
  have gl : ∀ y, G o y = G o o := fun y => (otherL y).trans (otherL o).symm
  have gr : ∀ y, G y o = G o o := fun y => (otherR y).trans (otherL o).symm
  have gn : ¬ ∀ t, t = G o o := fun h => many (fun t => (h t).trans (otherL o))
  have second' : ∀ i j z, hs_scale_table (Links (fun x y t => G x y = t)) (G o o) o (G o o)
      (fun x y t => G x y = t) i j z ↔ G i j = z :=
    (otherL o).symm ▸ second
  obtain ⟨_,_,_,lawG,_,_,offG,_,_⟩ := hs_exact_whole G G o (G o o) gl gr gn rfl second'
  have go : ∀ i j z, hs_rescale (Links (fun x y t => G x y = t)) (G o o) o (G o o)
      (fun x y t => G x y = t) i j z ↔ G i j = z := (lawG _).mpr rfl
  have hit {i j} (ij : KernelEdges K i j) :=
    hs_exact_constant_hit F left right zero ((law _).mpr rfl) split detect
      (fun x y a b h g => ((forth x y a).mp h).symm.trans ((forth x y b).mp g)) ij
  have make {i j} (h : F i j = o) : KernelEdges K i j := ⟨o,F o o,h,left⟩
  have dec (i j) : KernelEdges K i j ∨ ¬ KernelEdges K i j := by
    rcases split (F i j) with blank|active
    · have ow : SameRow Q o (F i j) := fun a =>
        ⟨fun h => (zero a h).elim,fun h => (blank a h).elim⟩
      exact .inl ⟨F i j,F o o,rfl,fun k => (first _ _ _).mp
        ⟨o,k,F o o,left k,(rows _ _).mpr ow,hs_exact_name (fun _ => Iff.rfl),
          hs_exact_name (fun _ => Iff.rfl)⟩⟩
    exact .inr (fun h => active ((hit h).1.symm ▸ zero))
  have test (i j) : Q i j ∨ ¬ Q i j := by
    rcases dec i j with h|h
    · exact .inl (.inl h)
    rcases dec j i with g|g
    · exact .inl (.inr g)
    exact .inr (fun r => r.elim h g)
  have fail {x t} (edge : KernelEdges K x t) : False := by
    have nx : ¬ Origin Q x := fun h => h t (.inl edge)
    obtain ⟨val,solo⟩ := hit edge
    have col (u) (nu : ¬ Origin Q u) : G u t = o :=
      (forth _ _ _).mp ⟨F o o,o,x,o,left,hs_exact_flat_sum split detect nu nx,val,
        .inl ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩⟩
    apply off
    apply hs_exact_saturated (t := t) (fun _ _ r => r.elim Or.inr Or.inl) live split test detect
    intro u nu
    exact .inl (make (hs_exact_zero_column (Q := Q) F G o (G o o) t gl gr gn go offG
      back solo col nx nu val))
  exact live (fun _ h => h.elim fail fail)

#print axioms hs_exact_constant_hit
#print axioms hs_exact_zero_column
#print axioms hs_exact_saturated
#print axioms hs_exact_orthogonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint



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

variable {H J A B : X → X → Prop}

/-- Any image of a live mark under a forward pair is live. -/
theorem hs_exact_live_image (zero : Origin Q o) (live : ¬ Origin Q e)
    (p : pmv_pair Q H J) (ea : H e a) : ¬ SameRow Q a o := by
  intro ao
  apply live
  intro k ek
  obtain ⟨b,kb⟩ := p.2.1.1 k
  exact zero b ((ao b).mp (p.2.2 ea kb ek))

/-- Two motions evaluated at the same point agree if their
    second legs send a shared column to the unit. -/
theorem hs_exact_same_column (sym : ∀ i j, Q i j → Q j i)
    (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e)
    (unit : ∀ i j, am_mul Q e o e i j ↔ SameRow Q i j)
    (p : pmv_pair Q H J) (q : pmv_pair Q A B) (ve : J v e) (we : B v e)
    (xy : H x y) (xz : A x z) : SameRow Q y z := by
  have swap {S T} (h : pmv_pair Q S T) : pmv_pair Q T S :=
    ⟨h.2.1,h.1,fun {_ _ _ _} r s t => sym _ _ (h.2.2 s r (sym _ _ t))⟩
  have r := hs_exact_reverse (reflect J H (swap p))
  have s := hs_exact_reverse (reflect B A (swap q))
  have nz := hs_exact_live_image zero live r ve
  intro k
  obtain ⟨t,tk⟩ := p.2.1.2.1 k
  obtain ⟨l,tl⟩ := q.2.1.1 t
  have kl : SameRow Q k l := hs_exact_cancel_input reflect unit nz
    (x := k) (y := l) (z := t) (.inr ⟨_,_,r,ve,tk⟩) (.inr ⟨_,_,s,we,tl⟩)
  have hl := ((reflect H J p).2.2 xy tk).symm.trans ((reflect A B q).2.2 xz tl)
  exact hl.trans ⟨fun h => sym _ _ ((kl z).mpr (sym _ _ h)),
    fun h => sym _ _ ((kl z).mp (sym _ _ h))⟩

/-- The action on an input has at most one output row.
    This follows by applying the reciprocal to both outputs. -/
theorem hs_exact_single (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e)
    (unit : ∀ i j, am_mul Q e o e i j ↔ SameRow Q i j)
    (nz : ¬ SameRow Q a o)
    (h : am_mul Q e o a x y) (g : am_mul Q e o a x z) : SameRow Q y z := by
  obtain ⟨_,nb,_,ab,_⟩ := hs_exact_active reflect zero live unit a nz ⟨_,_,h⟩
  exact hs_exact_cancel_input reflect unit nb
    (hs_exact_undo reflect zero live unit ab h) (hs_exact_undo reflect zero live unit ab g)

/-- The same two roots must work for both mixed products. No
    commutation law for all movements is postulated. -/
theorem hs_exact_roots (sym : ∀ i j, Q i j → Q j i)
    (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e)
    (unit : ∀ i j, am_mul Q e o e i j ↔ SameRow Q i j) :
    hs_rectangle Q e ↔
      ∀ a b, Aligned Q e a → Aligned Q e b → Origin Q a ∨ Origin Q b ∨
        ∃ u p t, (¬ SameRow Q u o) ∧ (¬ SameRow Q p o) ∧
          am_mul Q e o u u a ∧ am_mul Q e o p p b ∧
          am_mul Q e o u p t ∧ am_mul Q e o p u t := by
  have step {v u i j} (base : ∃ H J, pmv_pair Q H J ∧ H e u ∧ J v e)
      (test : ∃ A B, pmv_pair Q A B ∧ A i j ∧ B v e) : am_mul Q e o u i j := by
    obtain ⟨H,J,h,eu,ve⟩ := base
    obtain ⟨A,B,g,ij,we⟩ := test
    obtain ⟨z,iz⟩ := h.1.1 i
    have zj := hs_exact_same_column sym reflect zero live unit h g ve we iz ij
    exact hs_exact_alias (fun _ => Iff.rfl) zj (.inr ⟨H,J,h,eu,iz⟩)
  constructor
  · intro joint a b ea eb
    rcases joint a b ea eb with z|z|⟨u,v,p,q,t,r,s,m,n,i,j⟩
    · exact .inl z
    · exact .inr (.inl z)
    have nz {v u} (leg : ∃ H J, pmv_pair Q H J ∧ H e u ∧ J v e) : ¬ SameRow Q u o := by
      obtain ⟨_,_,h,eu,_⟩ := leg
      exact hs_exact_live_image zero live h eu
    exact .inr (.inr ⟨u,p,t,nz r,nz m,step r s,step m n,step r i,step m j⟩)
  intro roots a b ea eb
  rcases roots a b ea eb with z|z|⟨u,p,t,nu,np,aa,bb,up,pu⟩
  · exact .inl z
  · exact .inr (.inl z)
  obtain ⟨H,J,h,eu,ua⟩ := aa.resolve_left (fun r => nu r.1)
  obtain ⟨A,B,g,ep,pb⟩ := bb.resolve_left (fun r => np r.1)
  obtain ⟨v,ve⟩ := h.2.1.2.1 e
  obtain ⟨q,qe⟩ := g.2.1.2.1 e
  obtain ⟨i,pi⟩ := h.1.1 p
  obtain ⟨j,uj⟩ := g.1.1 u
  have it := hs_exact_single reflect zero live unit nu (.inr ⟨H,J,h,eu,pi⟩) up
  have jt := hs_exact_single reflect zero live unit np (.inr ⟨A,B,g,ep,uj⟩) pu
  exact .inr (.inr ⟨u,v,p,q,t,⟨H,J,h,eu,ve⟩,⟨H,J,h,ua,ve⟩,⟨A,B,g,ep,qe⟩,⟨A,B,g,pb,qe⟩,
    ⟨_,J,hs_exact_saturate h,⟨i,pi,it⟩,ve⟩,⟨_,B,hs_exact_saturate g,⟨j,uj,jt⟩,qe⟩⟩)

/-- The six placements in terms of comparisons on the recovered
    multiplication table. Both roots and the common mixed value
    are sought simultaneously. -/
theorem hs_exact_kernel_roots (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (agree : ∀ i j z, hs_scale_table (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ G i j = z)
    (keep : ∀ H J, pmv_pair (Links (fun i j t => F i j = t)) H J →
      ∀ x y u v, H x u → J y v → G u v = F x y) :
    let Q := Links (fun i j t => F i j = t)
    let e := F o o
    hs_rectangle Q e ↔
      ∀ a b, Aligned Q e a → Aligned Q e b → Origin Q a ∨ Origin Q b ∨
        ∃ u p t, (¬ SameRow Q u o) ∧ (¬ SameRow Q p o) ∧
          am_mul Q e o u u a ∧ am_mul Q e o p p b ∧
          am_mul Q e o u p t ∧ am_mul Q e o p u t := by
  intro Q e
  obtain ⟨_,_,_,_,zero,live,_,rows,_⟩ := hs_exact_whole F G o c left right many next agree
  have reflect := (hs_exact_invert F G o c left right many next agree keep).1
  exact hs_exact_roots (fun _ _ h => h.elim Or.inr Or.inl) reflect zero live rows

/-- If there is a nontrivial self-inverse coefficient, the
    equal-target case alone gives a four-cycle at the unit.
    All four arrows belong to one forward movement. Its first
    and third images are distinct mutual reciprocals. -/
theorem hs_exact_quarter (sym : ∀ i j, Q i j → Q j i)
    (reflect : ∀ H J, pmv_pair Q H J → sc_pair Q H J)
    (zero : Origin Q o) (live : ¬ Origin Q e)
    (unit : ∀ i j, am_mul Q e o e i j ↔ SameRow Q i j)
    (joint : hs_rectangle Q e) (square : am_mul Q e o d d e)
    (diff : ¬ SameRow Q d e) :
    ∃ u v H J, pmv_pair Q H J ∧ H e u ∧ H u d ∧ H d v ∧ H v e ∧
      am_mul Q e o u u d ∧ am_mul Q e o u v e ∧ am_mul Q e o v u e ∧
      (¬ SameRow Q u v) ∧ (¬ SameRow Q u e) ∧ (¬ SameRow Q u d) ∧
      (¬ SameRow Q v e) ∧ (¬ SameRow Q v d) ∧
      ∀ x z, (∃ s t w, am_mul Q e o u x s ∧ am_mul Q e o u s t ∧
        am_mul Q e o u t w ∧ am_mul Q e o u w z) ↔ SameRow Q x z := by
  obtain ⟨nd,⟨A,B,g,ed,_⟩,_⟩ := hs_exact_reciprocal reflect zero live square
  have al := (g.1.2.2 ed e).mp ⟨e,.inl rfl,fun _ => Iff.rfl⟩
  have ad : ¬ Origin Q d := fun z => nd
    (fun k => ⟨fun q => (z k q).elim,fun q => (zero k q).elim⟩)
  rcases (hs_exact_roots sym reflect zero live unit).mp joint d d al al with
    z|z|⟨u,_,_,nu,_,root,_⟩
  · exact (ad z).elim
  · exact (ad z).elim
  obtain ⟨H,J,p,eu,ud⟩ := root.resolve_left (fun r => nu r.1)
  let twice (S : X → X → Prop) (x y : X) := ∃ t, S x t ∧ S t y
  have line {S} (m : LineMotion Q S) : LineMotion Q (twice S) := by
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨t,it⟩ := m.1 i
      obtain ⟨j,tj⟩ := m.1 t
      exact ⟨j,t,it,tj⟩
    · intro j
      obtain ⟨t,tj⟩ := m.2.1 j
      obtain ⟨i,it⟩ := m.2.1 t
      exact ⟨i,t,it,tj⟩
    rintro _ _ ⟨_,h,r⟩ k
    exact (m.2.2 h k).trans (m.2.2 r k)
  have pp : pmv_pair Q (twice H) (twice J) := by
    refine ⟨line p.1,line p.2.1,?_⟩
    rintro _ _ _ _ ⟨_,h,r⟩ ⟨_,j,s⟩ q
    exact p.2.2 r s (p.2.2 h j q)
  have step {x y} (h : H x y) : am_mul Q e o u x y := .inr ⟨H,J,p,eu,h⟩
  have dbl {x y z} (h : H x y) (j : H y z) : am_mul Q e o d x z :=
    .inr ⟨_,_,pp,⟨u,eu,ud⟩,⟨y,h,j⟩⟩
  obtain ⟨v,dv⟩ := p.1.1 d
  obtain ⟨t,vt⟩ := p.1.1 v
  have te := hs_exact_single reflect zero live unit nd (dbl dv vt) square
  have uv : am_mul Q e o u v e := hs_exact_alias (fun _ => Iff.rfl) te (step vt)
  have vu := (hs_exact_reciprocal reflect zero live uv).2.2
  have single := fun {x y z} => hs_exact_single (x := x) (y := y) (z := z) reflect zero live unit nu
  have separate {x y z w} (h : H x y) (j : H z w) (r : SameRow Q x z) :
      SameRow Q y w := single (hs_exact_input r (step h)) (step j)
  have ue : ¬ SameRow Q u e := fun h => diff (fun k => (separate ud eu h k).trans (h k))
  have vd : ¬ SameRow Q v d := fun h =>
    diff (fun k => (h k).symm.trans (single (step dv) (hs_exact_input h uv) k))
  refine ⟨u,v,_,J,hs_exact_saturate p,⟨u,eu,fun _ => Iff.rfl⟩,⟨d,ud,fun _ => Iff.rfl⟩,
    ⟨v,dv,fun _ => Iff.rfl⟩,⟨t,vt,te⟩,root,uv,vu,?_,ue,?_,?_,vd,?_⟩
  · exact fun h => diff (single (hs_exact_input h root) uv)
  · exact fun h => vd (fun k => (separate ud dv h k).symm)
  · exact fun h => ue (single (step eu) (hs_exact_input h uv))
  intro x z
  have double {a b c} (ab : am_mul Q e o u a b) (bc : am_mul Q e o u b c) :
      am_mul Q e o d a c := by
    obtain ⟨i,ai⟩ := p.1.1 a
    obtain ⟨j,ij⟩ := p.1.1 i
    have jc := single (step ij) (hs_exact_input (single ab (step ai)) bc)
    exact hs_exact_alias (fun _ => Iff.rfl) jc (dbl ai ij)
  have once := hs_exact_roundtrip reflect zero live unit square x z
  constructor
  · rintro ⟨_,_,_,a,b,c,h⟩
    exact once.mp ⟨_,double a b,double c h⟩
  intro xz
  obtain ⟨i,xi⟩ := p.1.1 x
  obtain ⟨j,ij⟩ := p.1.1 i
  obtain ⟨k,jk⟩ := p.1.1 j
  obtain ⟨l,kl⟩ := p.1.1 k
  have xl := (hs_exact_roundtrip reflect zero live unit square x l).mp ⟨j,dbl xi ij,dbl jk kl⟩
  exact ⟨i,j,k,step xi,step ij,step jk,
    hs_exact_alias (fun _ => Iff.rfl) (fun a => (xl a).symm.trans (xz a)) (step kl)⟩

#print axioms hs_exact_live_image
#print axioms hs_exact_same_column
#print axioms hs_exact_single
#print axioms hs_exact_roots
#print axioms hs_exact_kernel_roots
#print axioms hs_exact_quarter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint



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

local notation "SmallPt" => Option (Bool × Bool)

/-- A finite consistency check. The second factor acts, and the
    actual table after its action differs at the old constant row.
    Every paired movement preserves the kernel and the recovered
    multiplication returns. The reconstructed opposite face has
    two distinct answers at the unit. The placements also fail. -/
theorem hs_exact_example :
    ∃ (F : SmallPt → SmallPt → SmallPt) (o e d : SmallPt),
      let K := fun x y z => F x y = z
      let Q := Links K
      o ≠ e ∧ d ≠ o ∧ d ≠ e ∧ (∀ y, F o y = e) ∧ (∀ x, F x o = e) ∧ F e e = o ∧
      (∀ c, (∀ x y z, hs_rescale Q e o c K x y z ↔ K x y z) ↔ c = e) ∧
      am_mul Q e o d e d ∧ (∀ y, hs_rescale Q e o d K o y d ∧ ¬ K o y d) ∧
      (¬ ∀ t, Aligned Q e t) ∧
      (∀ H, pmv_pair Q H Eq → ∀ x y, H x y → SameRow Q x y) ∧
      (∀ x y z, hs_scale_table Q e o e K x y z ↔ K x y z) ∧
      (∀ x y, SameRow Q x y → x = y) ∧
      (∀ H J, pmv_pair Q H J → ∀ x y a b, H x a → J y b → F a b = F x y) ∧
      (∀ i j k, hs_scale_table Q e o e (am_mul Q e o) i j k ↔ am_mul Q e o i j k) ∧
      (∀ R i j k, hs_scale_table Q e o e (hs_scale_table Q e o e R) i j k ↔
        hs_scale_table Q e o e R i j k) ∧
      (∀ x t, (∃ y, am_mul Q e o d x y ∧ am_mul Q e o d y t) ↔ x = t) ∧
      (∀ x, ¬ Origin Q x → hs_mate K x e o ∧ hs_mate K x e e) ∧
      hs_mate K e e o ∧ hs_mate K e e e ∧
      (¬ ∃ u, am_mul Q e o u u d) ∧ ¬ hs_rectangle Q e := by
  let o : SmallPt := none
  let e : SmallPt := some (false,false)
  let d : SmallPt := some (false,true)
  let f : SmallPt := some (true,false)
  let g : SmallPt := some (true,true)
  let F (x y : SmallPt) : SmallPt :=
    x.elim e (fun a => y.elim e (fun b =>
      bif Bool.xor (Bool.xor a.2 b.2) (a.1 && b.1) then e else o))
  let K := fun x y z => F x y = z
  let Q := Links K
  let flip (x : SmallPt) := x.map (fun a => (a.1,!a.2))
  have ne : o ≠ e := fun h =>
    Bool.noConfusion (show true = false from congrArg Option.isNone h)
  have live : d ≠ o := fun h =>
    Bool.noConfusion (show false = true from congrArg Option.isNone h)
  have diff : d ≠ e := fun h =>
    Bool.noConfusion (show true = false from congrArg (fun x => (x.getD (false,false)).2) h)
  have left : ∀ y, F o y = e := by intro y; cases y <;> rfl
  have right : ∀ x, F x o = e := by intro x; cases x <;> rfl
  have diag : F e e = o := rfl
  have sym : ∀ x y, F x y = F y x := by
    rintro (_|⟨i,p⟩) (_|⟨j,q⟩) <;> first | rfl | cases i <;> cases p <;> cases j <;> cases q <;> rfl
  have two : ∀ x y, F x y = o ∨ F x y = e := by
    rintro (_|⟨i,p⟩) (_|⟨j,q⟩) <;> first
      | exact .inr rfl
      | cases i <;> cases p <;> cases j <;> cases q <;> first | exact .inl rfl | exact .inr rfl
  have read : ∀ x y, Q x y ↔ F x y = o := hs_exact_binary F left right diag ne sym two
  have zero : Origin Q o := hs_exact_blank F left right (fun h => ne (diag.symm.trans h))
  have loop : Q e e := (read e e).mpr diag
  have twice : ∀ x, flip (flip x) = x := by
    rintro (_|⟨i,p⟩)
    · rfl
    cases p <;> rfl
  have row : ∀ i j, SameRow Q i j → i = j := by
    intro i j h
    have eq (t : SmallPt) : F i t = F j t := by
      have law := (read i t).symm.trans ((h t).trans (read j t))
      rcases two i t with r|r
      · exact r.trans (law.mp r).symm
      rcases two j t with s|s
      · exact (ne ((law.mpr s).symm.trans r)).elim
      exact r.trans s.symm
    let readBack (r s t : SmallPt) : SmallPt :=
      bif r.isNone then (bif s.isNone then e else f)
      else bif s.isNone then g else bif t.isNone then d else o
    have back : ∀ a, readBack (F a e) (F a f) (F a d) = a := by
      rintro (_|⟨r,s⟩)
      · rfl
      cases r <;> cases s <;> rfl
    exact (back i).symm.trans ((congrArg (fun r => readBack r (F i f) (F i d)) (eq e)).trans
      ((congrArg (fun s => readBack (F j e) s (F i d)) (eq f)).trans
        ((congrArg (readBack (F j e) (F j f)) (eq d)).trans (back j))))
  have common (x y t : SmallPt) (al : Aligned Q x y) (xt : Q x t) (yt : Q y t) : x = y := by
    obtain ⟨a,rfl|none,ay⟩ := al
    · exact row _ _ ay
    exact (none ⟨t,xt,(ay t).mpr yt⟩).elim
  have ef : ¬ Aligned Q e f := fun al => by
    have h := common e f e al loop ((read _ _).mpr rfl)
    exact Bool.noConfusion (show false = true from congrArg (fun x => (x.getD (false,false)).1) h)
  have eg : ¬ Aligned Q e g := fun al => by
    have h := common e g f al ((read _ _).mpr rfl) ((read _ _).mpr rfl)
    exact Bool.noConfusion (show false = true from congrArg (fun x => (x.getD (false,false)).1) h)
  have df : ¬ Aligned Q d f := fun al => by
    have h := common d f g al ((read _ _).mpr rfl) ((read _ _).mpr rfl)
    exact Bool.noConfusion (show false = true from congrArg (fun x => (x.getD (false,false)).1) h)
  have dg : ¬ Aligned Q d g := fun al => by
    have h := common d g d al ((read _ _).mpr rfl) ((read _ _).mpr rfl)
    exact Bool.noConfusion (show false = true from congrArg (fun x => (x.getD (false,false)).1) h)
  have blank : ∀ z, (∀ k, Aligned Q k z) → z = o := by
    rintro (_|⟨i,p⟩) all
    · rfl
    cases i <;> cases p
    · exact (ef (hs_exact_flip (all f))).elim
    · exact (df (hs_exact_flip (all f))).elim
    · exact (ef (all e)).elim
    exact (eg (all e)).elim
  have along (x : SmallPt) : Aligned Q x (flip x) := by
    refine ⟨flip x,.inr ?_,fun _ => Iff.rfl⟩
    rintro ⟨t,xt,yt⟩
    have a := (read _ _).mp xt
    have b := (read _ _).mp yt
    rcases x with _|⟨i,p⟩ <;> rcases t with _|⟨j,q⟩ <;> try cases i
    all_goals try cases p
    all_goals try cases j
    all_goals try cases q
    all_goals first | exact ne a.symm | exact ne b.symm
  have casesAll (x : SmallPt) : x = o ∨ x = e ∨ x = d ∨ x = f ∨ x = g := by
    rcases x with _|⟨i,p⟩
    · exact .inl rfl
    cases i <;> cases p
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    exact .inr (.inr (.inr (.inr rfl)))
  have slide (x k : SmallPt) (al : Aligned Q k x) : Aligned Q k (flip x) := by
    rcases casesAll k with h|h|h|h|h
    · cases h
      exact ⟨_,.inr (fun ⟨t,ot,_⟩ => zero t ot),fun _ => Iff.rfl⟩
    all_goals cases h
    all_goals rcases casesAll x with r|r|r|r|r <;> cases r
    all_goals first
      | exact al
      | exact along _
      | exact ⟨_,.inl rfl,fun _ => Iff.rfl⟩
      | exact (ef al).elim | exact (df al).elim | exact (eg al).elim | exact (dg al).elim
      | exact (ef (hs_exact_flip al)).elim | exact (df (hs_exact_flip al)).elim
      | exact (eg (hs_exact_flip al)).elim | exact (dg (hs_exact_flip al)).elim
  let T := fun i j => flip i = j
  have motion : LineMotion Q T := by
    refine ⟨fun x => ⟨_,rfl⟩,fun y => ⟨_,twice y⟩,?_⟩
    rintro x y rfl k
    exact ⟨slide x k,fun h => twice x ▸ slide (flip x) k h⟩
  have preserve : ∀ x y, F (flip x) (flip y) = F x y := by
    rintro (_|⟨i,p⟩) (_|⟨j,q⟩) <;> first | rfl | cases i <;> cases p <;> cases j <;> cases q <;> rfl
  have pair : pmv_pair Q T T := by
    refine ⟨motion,motion,?_⟩
    rintro x y _ _ rfl rfl xy
    exact (read _ _).mpr ((preserve x y).trans ((read x y).mp xy))
  have symQ (a b) (ab : Q a b) : Q b a := ab.elim Or.inr Or.inl
  have compare (S : SmallPt → SmallPt) (so : S o = o)
      (good : pmv_pair Q (fun i j => S i = j) (fun i j => S i = j))
      {H J : SmallPt → SmallPt → Prop} (p : pmv_pair Q H J) (he : H e (S e)) :
      ∀ x y, H x y ∨ J x y → S x = y := by
    have alongS (x y) (h : H x y ∨ J x y) : Aligned Q (S x) y := by
      have a := (good.1.2.2 (x := x) (y := S x) rfl (S x)).mpr
        ⟨_,.inl rfl,fun _ => Iff.rfl⟩
      exact h.elim (fun r => (p.1.2.2 r _).mp a) (fun r => (p.2.1.2.2 r _).mp a)
    have step {x t} (xt : Q x t) (ht : H t (S t)) (jt : J t (S t)) :
        H x (S x) ∧ J x (S x) ∧ ∀ y, H x y ∨ J x y → S x = y := by
      have edge : Q (S x) (S t) := good.2.2 rfl rfl xt
      have fix (y) (h : H x y ∨ J x y) : S x = y :=
        common _ _ _ (alongS _ _ h) edge (h.elim
          (fun r => p.2.2 r jt xt) (fun r => symQ _ _ (p.2.2 ht r (symQ _ _ xt))))
      obtain ⟨a,ha⟩ := p.1.1 x
      obtain ⟨b,jb⟩ := p.2.1.1 x
      exact ⟨(fix a (.inl ha)).symm ▸ ha,(fix b (.inr jb)).symm ▸ jb,fix⟩
    obtain ⟨v,ev⟩ := p.2.1.1 e
    have sv : S e = v := common _ _ _ (alongS _ _ (.inr ev))
      (good.2.2 rfl rfl loop) (symQ _ _ (p.2.2 he ev loop))
    have je : J e (S e) := sv.symm ▸ ev
    obtain ⟨hf,jf,fixF⟩ := step (x := f) ((read _ _).mpr rfl) he je
    obtain ⟨hg,jg,fixG⟩ := step (x := g) ((read _ _).mpr rfl) hf jf
    intro x y h
    rcases casesAll x with r|r|r|r|r <;> cases r
    · apply so.trans
      exact (blank y (fun k => h.elim
        (fun r => (p.1.2.2 r k).mp ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ => Iff.rfl⟩)
        (fun r => (p.2.1.2.2 r k).mp ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ => Iff.rfl⟩))).symm
    · exact (step loop he je).2.2 y h
    · exact (step (x := d) ((read _ _).mpr rfl) hg jg).2.2 y h
    · exact fixF y h
    exact fixG y h
  have classify {H J : SmallPt → SmallPt → Prop} (p : pmv_pair Q H J) :
      (∀ x y, H x y ∨ J x y → x = y) ∨ (∀ x y, H x y ∨ J x y → flip x = y) := by
    obtain ⟨v,ev⟩ := p.1.1 e
    have a := (p.1.2.2 ev e).mp ⟨_,.inl rfl,fun _ => Iff.rfl⟩
    rcases casesAll v with r|r|r|r|r <;> cases r
    · obtain ⟨j,ej⟩ := p.2.1.1 e
      exact (zero _ (p.2.2 ev ej loop)).elim
    · exact .inl (compare (fun i => i) rfl (hs_exact_id Q) p ev)
    · exact .inr (compare flip rfl pair p ev)
    · exact (ef a).elim
    exact (eg a).elim
  have unitMove (i j) (m : am_mul Q e o e i j) : i = j := by
    rcases m with ⟨r,_⟩|⟨H,J,p,ee,ij⟩
    · exact (ne (row _ _ r).symm).elim
    exact compare (fun i => i) rfl (hs_exact_id Q) p ee _ _ (.inl ij)
  have whole : ∀ x y z, hs_scale_table Q e o e K x y z ↔ K x y z := by
    intro x y z
    constructor
    · rintro ⟨a,b,t,h,ax,by',tz⟩
      have i := unitMove _ _ ax
      have j := unitMove _ _ by'
      have k := unitMove _ _ tz
      cases i; cases j; cases k
      exact h
    have idm (t) : am_mul Q e o e t t := hs_exact_name (fun _ => Iff.rfl)
    exact fun h => ⟨x,y,z,h,idm _,idm _,idm _⟩
  have sign (x y) : am_mul Q e o d x y ↔ flip x = y := by
    constructor
    · rintro (⟨r,_⟩|⟨_,_,p,ed,xy⟩)
      · exact (live (row _ _ r)).elim
      exact compare flip rfl pair p ed _ _ (.inl xy)
    exact fun h => .inr ⟨T,T,pair,rfl,h⟩
  have inverse (x t) : (∃ y, am_mul Q e o d x y ∧ am_mul Q e o d y t) ↔ x = t := by
    constructor
    · rintro ⟨y,xy,yt⟩
      exact (twice x).symm.trans ((congrArg flip ((sign _ _).mp xy)).trans ((sign _ _).mp yt))
    rintro rfl
    exact ⟨_,(sign _ _).mpr rfl,(sign _ _).mpr (twice _)⟩
  have noRoot : ¬ ∃ u, am_mul Q e o u u d := by
    rintro ⟨u,⟨_,r⟩|⟨_,_,h,eu,ud⟩⟩
    · exact live (row _ _ r)
    rcases classify h with i|i
    · exact diff ((i _ _ (.inl eu)).trans (i _ _ (.inl ud))).symm
    exact diff ((i _ _ (.inl ud)).symm.trans
      ((congrArg flip (i _ _ (.inl eu)).symm).trans (twice e)))
  have act : am_mul Q e o d e d := .inr ⟨T,T,pair,rfl,rfl⟩
  have same := hs_exact_binary_return F two zero loop blank (fun z h => (row _ _ h).symm)
  have law := hs_exact_graph (e := e) (o := o) F left right diag ne ⟨e,same⟩
  have atD : Q d d := (read _ _).mpr rfl
  have split (x) : Origin Q x ∨ ¬ Origin Q x := by
    rcases casesAll x with r|r|r|r|r <;> cases r
    · exact .inl zero
    · exact .inr (fun h => h e loop)
    · exact .inr (fun h => h d atD)
    · exact .inr (fun h => h e ((read f e).mpr rfl))
    exact .inr (fun h => h d ((read g d).mpr rfl))
  have radial (k) : Radial Q k (flip k) := by
    obtain ⟨a,r,t⟩ := along k
    exact (row a (flip k) t) ▸ r
  have detect (k) (active : ¬ Origin Q k) (x) (quiet : sx_quiet Q k x) : Origin Q x := by
    have miss := quiet k (.inl rfl)
    have other := quiet (flip k) (radial k)
    rcases casesAll k with r|r|r|r|r <;> cases r
    · exact (active zero).elim
    all_goals rcases casesAll x with s|s|s|s|s <;> cases s
    all_goals first
      | exact zero
      | exact (miss ((read _ _).mpr rfl)).elim
      | exact (other ((read _ _).mpr rfl)).elim
  have conflict := hs_exact_ambiguous (K := K) (e := e) (a := e) (b := d) (t := e)
    left split detect (fun h => h e loop) (fun h => h d atD) diag rfl
  have intact (H J) (p : pmv_pair Q H J) (x y a b) (h : H x a) (j : J y b) :
      F a b = F x y := by
    rcases classify p with i|i
    · exact (congrArg (fun t => F t b) (i _ _ (.inl h)).symm).trans
        (congrArg (F x) (i _ _ (.inr j)).symm)
    exact (congrArg (fun t => F t b) (i _ _ (.inl h)).symm).trans
      ((congrArg (F (flip x)) (i _ _ (.inr j)).symm).trans (preserve x y))
  have fail : ¬ hs_rectangle Q e := by
    intro joint
    have roots := (hs_exact_kernel_roots F F o e left right (fun h => ne (h o)) rfl whole intact).mp joint
    rcases roots d d (along e) (along e) with b|b|⟨u,_,_,_,_,square,_⟩
    · exact b d atD
    · exact b d atD
    exact noRoot ⟨u,square⟩
  obtain ⟨_,_,back,again⟩ := hs_exact_recover F F o e left right (fun h => ne (h o)) rfl whole
  exact ⟨F,o,e,d,ne,live,diff,left,right,diag,law.1,act,
    fun y => ⟨⟨e,left y,act⟩,fun h => diff (h.symm.trans (left y))⟩,law.2.2.2.1,law.2.2.2.2,whole,row,intact,back,again,inverse,conflict,
    (conflict e (fun h => h e loop)).1,(conflict e (fun h => h e loop)).2,noRoot,fail⟩

#print axioms hs_exact_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

