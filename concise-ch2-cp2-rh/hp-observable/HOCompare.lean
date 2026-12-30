import HOExact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {φ ψ ρ σ : (X → X → X) → X}
variable {A B C E G J N P' S : X × ((X → X → X) → X)}
variable {U V W Y Z : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))}
variable {l x' y' z' p' q' u' v' a' b' c' d' : X}

/-- The two old diagonal readings on a single step, in the same
    recovered frame. Neither a join nor an eigenvalue is specified. -/
def HODiagonal (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (p d b : X) : Prop :=
  ∃ u g, PrimeProbe Q e o K L b d p e o u ∧
    PrimeProbe Q e o K L b d o o e g ∧ IntrinsicSum Q u g o

/-- The two diagonal entries are read directly on the recovered faces.
    No use of a graph mode, an action, or a previous trace theorem. -/
theorem ho_diagonal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (fr : PlaneFrame Q e o e e b) (dd : am_mul Q e o d d z) :
    HODiagonal Q e o K L p d b ↔ IntrinsicSum Q q z o := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨t,zn⟩ := (an_group w).reversible.toProbeSum.total z n
  have one := fun {v : X} => prime_probe_value (v:=v) w k' l' fr dd
    (show NormAt Q e o p n from ⟨r,pr,pn⟩) zn am_one_left (am_null w) (zero t).2
  have two := fun {v : X} => prime_probe_value (v:=v) w k' l' fr dd
    (show NormAt Q e o o o from ⟨o,am_star_zero,am_zero_left⟩) (zero z).2 am_zero_left
      am_unit (zero e).1
  constructor
  · rintro ⟨u,g,hu,hg,ug⟩
    have te := (ag_rows w (one.mp hu) (two.mp hg) am_refl).mp ug
    exact defect_assoc w en (an_swap w zn) (an_swap w te)
  intro qz
  exact ⟨t,e,one.mpr am_refl,two.mpr am_refl,an_swap w (az_rotate w en (an_swap w zn) qz)⟩

/-- Exact one-step correspondence for either orientation of the turn. -/
theorem ho_compare (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (fr : PlaneFrame Q e o e e b) (hi : Turn Q e o i)
    (ih : am_mul Q e o i h d) (rh : Aligned Q e h) :
    (HODiagonal Q e o K L p d b ↔ GraphNull Q e o K L d HOPlaces (HOSum Q o) (HOEdge Q e o K L p)) ∧
    (HODiagonal Q e o K L p d b ↔ ∃ U V, HOEigen Q e o K L p h U V) := by
  obtain ⟨a,hh,_⟩ := am_total w rh h
  obtain ⟨z,az,_⟩ := (an_group w).inverse a
  obtain ⟨m,em,ii⟩ := hi
  have dd := aq_quad w ii hh ih ih (sign_mul w em az)
  have diag := ho_diagonal w k' l' pr pn en fr dd
  refine ⟨diag.trans (ho_graph w k' l' pr pn en dd).symm,
    diag.trans (Iff.trans ?_ (ho_live w k' l' pr pn en).symm)⟩
  constructor
  · intro qz
    exact am_move w hh am_refl am_refl (an_unique w (an_swap w az) (an_swap w qz))
  intro hq
  exact (ag_rows w (am_congr w hh hq am_refl am_refl) am_refl am_refl).mp az

#print axioms HODiagonal
#print axioms ho_diagonal
#print axioms ho_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
