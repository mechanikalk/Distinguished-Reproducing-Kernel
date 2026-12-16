import FoldOrbits
import ClosureStore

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

/-- Exact reproduction of all comparable output pairs, stated
    without a mark, a field, a probe language or growth. At a
    returning table this is equivalent to the named datum. -/
theorem hs_echo_all (whole : WholeComparison K) :
    Concise.ContactInput.datum (Links K) ↔
    ∀ a b c d x y, K a b x → K c d y →
    (Origin (Links K) x ↔ Origin (Links K) y) →
      ∃ i j u v M N, K i j u ∧ K j i v ∧ LinkedPair K M N ∧ M x u ∧ N y v := by
  obtain ⟨e,f,o,r⟩ := comparison_one.mp whole
  constructor
  · intro datum a b c d x y ab cd flags
    have full := hs_echo_full r ((hs_echo_criterion r).mp datum)
    obtain ⟨i,u,v,ie,ei,same⟩ := cl_all r (cl_history r full) ab cd
    obtain ⟨M,N,p⟩ := (hs_echo_reverse r (lg_radial r.2 ab) (lg_radial r.2 cd)
      ie ei same).mpr flags
    exact ⟨i,e,u,v,M,N,ie,ei,p⟩
  intro copy
  apply (hs_echo_criterion r).mpr
  intro x d xe diff
  exact copy x e o e d e xe (r.1.1 e)
    ⟨fun z => (diff (r.spine.pin z)).elim,fun z => (r.spine.unit z).elim⟩

/-- The paired symmetry acts on every entry of both faces at the
    unchanged output name, even away from the matched inputs. -/
theorem hs_echo_both (r : ReturnsAt K e f o) (full : cl_full K)
    (pair : LinkedPair K M N) (xu : M x u) (yv : N y v) (z : X) :
    (K x y z ↔ K u v z) ∧ (K y x z ↔ K v u z) ∧
    (hs_dual K x y z ↔ hs_dual K u v z) ∧ (hs_dual K y x z ↔ hs_dual K v u z) := by
  have second := (hs_group_duality (hs_heat_faces r ((hs_heat_full r).mpr full))).1
  have left := (ro_sign_labels (nx_partner r) (r.source.paired_probes pair xu yv) z).2
  have right := (ro_sign_labels (nx_partner r) (r.source.paired_probes pair.swap yv xu) z).2
  exact ⟨(pair.2.2 xu yv z).1,(pair.2.2 xu yv z).2,
    (second x y z).trans (left.trans (second u v z).symm),
    (second y x z).trans (right.trans (second v u z).symm)⟩

/-- Every existing ordered store already realizes the exact symmetry
    criterion on its own representatives. The mixed case is impossible
    for any paired symmetry mapping to those two outputs. -/
theorem hs_echo_store (r : ReturnsAt K e f o) {S T : X → Prop}
    (store : cl_store K S T t) :
    ∃ F : X × X → X → Prop,
      (∀ x y, cl_emits K S x → cl_emits K S y → ∃ i, F (x,y) i) ∧
      (∀ a i j, F a i → F a j → i=j) ∧
      (∀ a b i j, F a i → F b j → SameRow (Links K) i j → a=b) ∧
      ∀ x y i, F (x,y) i → T i ∧ (∀ w, Growth.Step K S w → ¬ SameRow (Links K) i w) ∧
        ∃ u v, T u ∧ T v ∧ K i t u ∧ K t i v ∧ SameProbes (Links K) x y u v ∧
          ((∃ M N, LinkedPair K M N ∧ M x u ∧ N y v) ↔
            (Origin (Links K) x ↔ Origin (Links K) y)) := by
  obtain ⟨F,get,one,sep,read⟩ := store
  refine ⟨F,get,one,sep,?_⟩
  intro x y i hi
  obtain ⟨⟨_,_,_,_,ab⟩,⟨_,_,_,_,cd⟩,ti,new,u,v,tu,tv,it,ti',same,_⟩ := read (x,y) i hi
  exact ⟨ti,new,u,v,tu,tv,it,ti',same,
    hs_echo_reverse r (lg_radial r.2 ab) (lg_radial r.2 cd) it ti' same⟩

#print axioms hs_echo_all
#print axioms hs_echo_both
#print axioms hs_echo_store
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
