import ReturnNextInfiniteSearch

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {S T : X → Prop}

def nx_inf_old (K : X → X → X → Prop) (S : X → Prop) (i : X × X) :=
  cl_emits K S i.1 ∧ cl_emits K S i.2

def nx_inf_valid (K : X → X → X → Prop) (S : X → Prop) (y : X) (F : X × X → X) :=
  ∀ i, nx_inf_old K S i →
    (∀ z, Growth.Step K S z → F i ≠ z) ∧
    (∀ j, nx_inf_old K S j → F i = F j → i=j) ∧
    ∃ a b, K (F i) y a ∧ K y (F i) b ∧ SameProbes (Links K) i.1 i.2 a b

theorem nx_inf_test (r : ReturnsAt K e f o) (fs : Batch S)
    (split : ∀ a b : X, a=b ∨ a≠b) (y : X) (F : X × X → X) :
    nx_inf_valid K S y F ∨ ¬ nx_inf_valid K S y F := by
  have fin : Batch (nx_inf_old K S) := cl_pairs (cl_finite r fs) (cl_finite r fs)
  apply nx_inf_all fin
  intro i
  have fresh := nx_inf_all (Release.finite_next r fs) (fun z => F i ≠ z)
    (fun z => (split (F i) z).elim (fun eq => .inr (fun ne => ne eq)) Or.inl)
  have inj := nx_inf_all fin (fun j => F i = F j → i=j) (by
    intro j
    rcases split (F i) (F j) with eq|no
    · rcases split i.1 j.1 with fst|ne
      · rcases split i.2 j.2 with snd|ne
        · exact .inl (fun _ => Prod.ext fst snd)
        exact .inr (fun h => ne (congrArg Prod.snd (h eq)))
      exact .inr (fun h => ne (congrArg Prod.fst (h eq)))
    exact .inl (fun h => (no h).elim))
  rcases fresh with fr|no
  · rcases inj with ij|no
    · rcases nx_inf_hit r (F i) y i.1 i.2 with hit|no
      · exact .inl ⟨fr,ij,hit⟩
      exact .inr (fun h => no h.2.2)
    exact .inr (fun h => no h.2.1)
  exact .inr (fun h => no h.1)

theorem nx_inf_supply (r : ReturnsAt K e f o) (test : sy_table K)
    {C : Nat → X × X → X} (codes : nx_inf_codes X C)
    (fs : Batch S) (top : cl_bound K S y) : ∃ n, nx_inf_valid K S y (C n) := by
  obtain ⟨m,sm,mm⟩ := top.1
  obtain ⟨_,_,_,F,get,_,inj,read⟩ := cl_build r ((sy_table_iff r).mp test) fs
    (.inr ⟨m,m,sm,sm,mm⟩) (Temperature.diagonal r mm).2.2
  obtain ⟨n,w⟩ := codes (nx_inf_old K S) (cl_pairs (cl_finite r fs) (cl_finite r fs))
    F (fun i h => get _ _ h.1 h.2)
  refine ⟨n,?_⟩
  intro i old
  obtain ⟨_,_,_,fr,a,b,_,_,l,m,hit,_⟩ := read i _ (w _ old)
  exact ⟨fun z hz eq => fr z hz (eq ▸ (show SameRow (Links K) (C n i) (C n i) from fun _ => Iff.rfl)),
    fun j oj eq => inj _ _ _ _ (w _ old) (w _ oj) (eq ▸ (show SameRow (Links K) (C n i) (C n i) from fun _ => Iff.rfl)),
    a,b,l,m,hit⟩

/-- The deterministic successor also adjoins one scheduled point.
    The schedule eventually covers the carrier. -/
def nx_inf_next (K : X → X → X → Prop) (C : Nat → X × X → X)
    (S : X → Prop) (p z : X) :=
  ∃ y n, cl_bound K S y ∧ nx_inf_valid K S y (C n) ∧
    (∀ k, nx_inf_valid K S y (C k) → n ≤ k) ∧
    (Growth.Step K (fun x => Growth.Step K S x ∨ ∃ i, nx_inf_old K S i ∧ C n i=x) z ∨ z=p)

#print axioms nx_inf_old
#print axioms nx_inf_valid
#print axioms nx_inf_test
#print axioms nx_inf_supply
#print axioms nx_inf_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
