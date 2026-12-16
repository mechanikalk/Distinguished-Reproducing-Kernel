import SignedFeedbackReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

variable {Z : X → X → X → X → Prop}
variable {I J : X → Prop} {a' b' c' d' u' v' x' y' z' : X}

/-- A candidate need only give the right self-adjoint reading on the
    shifted scalar column. The other component is left unrestricted. -/
def hs_trace_column (Q : X → X → Prop) (e o : X) (U : X → X → X → Prop) :=
  ∀ x a z, Aligned Q e x → IntrinsicSum Q e x a → U x e z →
    ∃ p t n u, am_star Q e o a p ∧ IntrinsicSum Q a p t ∧ am_mul Q e o a p n ∧
      hs_cut_trace Q e o t n u ∧ hs_trace Q e o z u

theorem hs_column_cube (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (rx : Aligned Q e x) (ex : IntrinsicSum Q e x a) (k : K x e z) : hs_cube Q e o a z := by
  have ra := an_sum_axis w am_unit rx ex
  obtain ⟨d,aa,_⟩ := am_total w ra a
  obtain ⟨b,ad,_⟩ := am_total w ra d
  have h : ac_compact Q e o x e b := ⟨x,ap_scalar w rx,a,d,ex,aa,ad⟩
  exact ⟨d,aa,am_move w ad am_refl am_refl (ac_compact_unique w h ((first x e z).mp k))⟩

theorem hs_column_shared_trace (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (read : hs_trace_column Q e o U) (rx : Aligned Q e x) (ex : IntrinsicSum Q e x a)
    (k : K x e z) (h : U x e r) : ∃ u, hs_trace Q e o z u ∧ hs_trace Q e o r u := by
  obtain ⟨p,t,n,u,ap,at',an,run,ru⟩ := read x a r rx ex h
  exact ⟨u,(hs_cut_trace_iff w ap at' an (hs_column_cube w first rx ex k)).mp run,ru⟩

/-- The trace at a second input gives the missing component because
    both tables have to rotate their readings by the very same turn. -/
theorem hs_column_two_inputs (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ij : am_star Q e o i j) (ne : ¬ SameRow Q i j)
    (std : hs_turn_column Q e o i j K) (total : ∀ a, Aligned Q e a → ∃ t, U a e t)
    (turn : hs_turn_column Q e o i j U) (read : hs_trace_column Q e o U)
    (rx : Aligned Q e x) (k : K x e z) (h : U x e r) : SameRow Q z r := by
  obtain ⟨a,_,ex,_⟩ := ah_sum w am_unit rx
  obtain ⟨b,ia,_⟩ := am_total w (am_star_axis w ij) a
  obtain ⟨y,ey⟩ := (an_group w).reversible.onto e b
  have ry := az_diff_axis w am_unit (am_closed w ia (an_sum_axis w am_unit rx ex)) ey
  obtain ⟨s,ks,_⟩ := hs_output_rows w (.inl first) y e
  obtain ⟨v,hv⟩ := total y ry
  obtain ⟨_,zu,ru⟩ := hs_column_shared_trace w first read rx ex k h
  obtain ⟨_,sl,vl⟩ := hs_column_shared_trace w first read ry ey ks hv
  exact hs_trace_separates w (am_star_rev w ij) (fun ji => ne (am_rev ji)) zu ru
    (std _ _ _ _ _ _ rx ex ia ey k ks) (turn _ _ _ _ _ _ rx ex ia ey h hv) sl vl

/-- No choice between the two input orders is imposed on a candidate.
    The agreement of partitions still includes totality on output rows. -/
theorem hs_column_joint (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ i j, ¬ SameRow Q i j ∧ am_star Q e o i j ∧ IntrinsicSum Q i j o ∧ am_mul Q e o i j e ∧
      ∀ V, hs_pattern Q K V →
        ((∀ x y z, K x y z ↔ V x y z) ↔ hs_turn_column Q e o i j V ∧ hs_trace_column Q e o V) := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,inj,unit,_,ne,star,opp,_⟩ := an_quarter w en
  have std := hs_compact_turn w first ii inj
  refine ⟨i,j,ne,star,opp,unit,?_⟩
  intro V pattern
  refine (hs_column_exact w first second pattern).trans ?_
  constructor
  · intro col
    constructor
    · intro x a y b r s rx ex ia ey xr ys
      have ry := az_diff_axis w am_unit (am_closed w ia (an_sum_axis w am_unit rx ex)) ey
      exact std _ _ _ _ _ _ rx ex ia ey ((col x r rx).mpr xr) ((col y s ry).mpr ys)
    intro x a z rx ex h
    have cube := hs_column_cube w first rx ex ((col x z rx).mpr h)
    have ra := an_sum_axis w am_unit rx ex
    obtain ⟨p,rp,ap,_⟩ := am_star_total w ra
    obtain ⟨t,_,at',_⟩ := ah_sum w ra rp
    obtain ⟨m,an,_⟩ := am_total w ra p
    obtain ⟨d,aa,ad⟩ := cube
    obtain ⟨u,zu⟩ := hs_trace_total w (am_closed w ad (am_closed w aa ra))
    exact ⟨p,t,m,u,ap,at',an,(hs_cut_trace_iff w ap at' an ⟨d,aa,ad⟩).mpr zu,zu⟩
  rintro ⟨turn,read⟩ x z rx
  obtain ⟨a,k,fibre⟩ := hs_output_rows w (.inl first) x e
  obtain ⟨b,h,row⟩ := pattern.1 x e
  have total (b : X) (_ : Aligned Q e b) : ∃ t, V b e t := by
    obtain ⟨t,hb,_⟩ := pattern.1 b e
    exact ⟨t,hb⟩
  have ab := hs_column_two_inputs w first star ne std total turn read rx k h
  exact (fibre z).trans (Iff.trans ⟨am_trans (am_rev ab),am_trans ab⟩ (row z).symm)

#print axioms hs_trace_column
#print axioms hs_column_cube
#print axioms hs_column_shared_trace
#print axioms hs_column_two_inputs
#print axioms hs_column_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
