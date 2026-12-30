import RHReadback
import Response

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

variable {K L : X → X → X → Prop}

/-- Read both faces at a pair and again after adding the first point
    to itself. All input names are existential. Only the four returned
    entries and their candidate pairing remain visible. -/
def DoubleProbe (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (k l m n a : X) : Prop :=
  ∃ x y u, IntrinsicSum Q x x u ∧ K x y k ∧ L x y l ∧
    K u y m ∧ L u y n ∧ ap_value Q e o x y a

/-- A disagreement at both probes would require the product of the
    two competing pairing values to be three both before and after
    doubling. That would make the square of two equal to one. -/
theorem probe_match (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ha : DoubleProbe Q e o K L k l m n a)
    (hb : DoubleProbe Q e o K L k l m n b) : SameRow Q a b := by
  obtain ⟨x,y,u,xx,kx,lx,ku,lu,xy⟩ := ha
  obtain ⟨s,r,v,ss,ks,ls,kv,lv,sr⟩ := hb
  have hit : hs_match K L x y s r := ⟨⟨k,kx,ks⟩,l,lx,ls⟩
  have again : hs_match K L u y v r := ⟨⟨m,ku,kv⟩,n,lu,lv⟩
  exact ap_unique w (hs_match_twice w xy xx ss (hs_match_tables k' l' hit)
    (hs_match_tables k' l' again)) sr

/-- The same four entries identify any pairing on the entire plane.
    This also covers pairs on the exceptional locus of the reciprocal. -/
theorem probe_reads (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y a) :
    ∃ u k l m n, IntrinsicSum Q x x u ∧ K x y k ∧ L x y l ∧ K u y m ∧ L u y n ∧
      ∀ b, DoubleProbe Q e o K L k l m n b ↔ b = a := by
  obtain ⟨u,xx⟩ := (an_group w).reversible.toProbeSum.total x x
  obtain ⟨⟨k,kx,_⟩,⟨l,lx,_⟩⟩ := ac_total w x y
  obtain ⟨⟨m,ku,_⟩,⟨n,lu,_⟩⟩ := ac_total w u y
  have a₁ := (k' x y k).mpr kx
  have a₂ := (l' x y l).mpr lx
  have b₁ := (k' u y m).mpr ku
  have b₂ := (l' u y n).mpr lu
  have ha : DoubleProbe Q e o K L k l m n a := ⟨x,y,u,xx,a₁,a₂,b₁,b₂,xy⟩
  refine ⟨u,k,l,m,n,xx,a₁,a₂,b₁,b₂,fun b =>
    ⟨fun hb => pin (rw_exact pin xy.1) (probe_match w k' l' hb ha),?_⟩⟩
  rintro rfl
  exact ha

/-- Global reading on the supplied tables, including arguments outside
    the ball and arguments without a lattice presentation. -/
theorem probe_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    ∃ a u k l m n, ap_value Q e o x y a ∧ IntrinsicSum Q x x u ∧
      K x y k ∧ L x y l ∧ K u y m ∧ L u y n ∧
      ∀ b, DoubleProbe Q e o K L k l m n b ↔ b = a := by
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨u,k,l,m,n,hit⟩ := probe_reads w pin k' l' xy
  exact ⟨a,u,k,l,m,n,xy,hit⟩

#print axioms probe_match
#print axioms probe_reads
#print axioms probe_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
