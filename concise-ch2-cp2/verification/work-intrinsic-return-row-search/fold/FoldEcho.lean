import SignedExactAdmission
import ClosureAll
import PairRoots

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis product_axis)
open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Every successful comparison of two answers is already represented
    by one live answer in the reference column paired with the reference.
    A paired symmetry preserves this particular successful comparison. -/
theorem hs_echo_full (r : ReturnsAt K e f o)
    (copy : ∀ x d, K x e d → d≠o →
      ∃ i j u v M N, K i j u ∧ K j i v ∧ LinkedPair K M N ∧ M d u ∧ N e v) :
    cl_full K := by
  rintro D dil ⟨_,_,_,_,_,_,l,m,hit⟩
  obtain ⟨x,d,xe,same⟩ := cl_combine r l m
  have old := (same D dil).mp hit
  have diff : d≠o := by
    rintro rfl
    obtain ⟨t,_,dt⟩ := old
    exact r.spine.origin t dt
  obtain ⟨i,j,u,v,_,_,ij,ji,p,du,ev⟩ := copy x d xe diff
  exact ⟨i,j,u,v,ij,ji,(r.source.paired_probes p du ev D dil).mp old⟩

/-- Recover the actual symmetry, including its action on every
    other comparison. The common endpoint can be the reference.
    This works for live answers anywhere in the table. -/
theorem hs_echo_link (r : ReturnsAt K e f o) (full : cl_full K)
    (xy : K x y d) (diff : d≠o) :
    ∃ i u v M N, K i e u ∧ K e i v ∧ LinkedPair K M N ∧ M d u ∧ N e v := by
  have p := r.spine
  obtain ⟨i,u,v,iu,iv,sq⟩ := pp_root r (cl_history r full) xy
  have adj := Cycle.flip r iv iu
  have nu := Temperature.live_right p sq (fun z => diff (p.pin z))
  have vo : v≠o := by
    intro eq
    subst v
    have uo := adjoint_unique p adj (adjoint_zero p)
    exact nu (uo.symm ▸ p.origin)
  obtain ⟨N,M,link,ev⟩ :=
    (r.1.2.2.1.1 v ((p.aligned_axis v).mpr (lg_radial r.2 iv))).resolve_left vo
  obtain ⟨z,dz⟩ := link.2.1.1 d
  have rz := (p.aligned_axis z).mp ((link.2.1.2.2 dz e).mp (rw_align (product_axis sq)))
  obtain ⟨a,zu⟩ := p.product rz (product_axes sq).1
  have da := (probe_equal p (p.unit_pair (product_axis sq)) (line_pair p rz adj zu)).mp
    (r.source.paired_probes link.swap dz ev)
  subst a
  have eq := p.cancel_right nu zu sq
  subst z
  exact ⟨i,u,v,M,N,iu,iv,link.swap,dz,ev⟩

/-- At a returning table, testing only live outputs in the reference
    column is equivalent to the named contact datum. -/
theorem hs_echo_criterion (r : ReturnsAt K e f o) :
    Concise.ContactInput.datum (Links K) ↔
    ∀ x d, K x e d → d≠o →
      ∃ i j u v M N, K i j u ∧ K j i v ∧ LinkedPair K M N ∧ M d u ∧ N e v := by
  apply ((hs_exact_admission r).trans ((hs_heat_pair r).symm.trans (hs_heat_full r))).trans
  refine ⟨?_,hs_echo_full r⟩
  intro full x d xe diff
  obtain ⟨i,u,v,M,N,w⟩ := hs_echo_link r full xe diff
  exact ⟨i,e,u,v,M,N,w⟩

#print axioms hs_echo_full
#print axioms hs_echo_link
#print axioms hs_echo_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
