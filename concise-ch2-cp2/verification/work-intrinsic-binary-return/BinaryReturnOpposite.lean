import BinaryReturnUnit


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

/-- On the same incidence graph the unit can move. Moving the
    unit coherently transports both signs, operations and readings.
    With the input pair fixed, it is precisely a change of output. -/
theorem br_coherent (h : br_law Q e f o) (one : rl_once Q e o)
    (k : br_law Q a b c) (two : rl_once Q a c) (D : X → X → Prop) :
    let A := br_table Q e f o
    let B := br_table Q a b c
    Transport A D ∧ D e a ↔ CoherentMove D Q Q e a A B ∧
      (∀ x y u v, D u v → (A x y u ↔ B x y v)) := by
  intro A B
  obtain ⟨_,r⟩ := br_realizes h one
  obtain ⟨_,s⟩ := br_realizes k two
  constructor
  · rintro ⟨m,ea⟩
    have sym := (br_symmetry h one D).mp m
    have n := (br_symmetry k two D).mpr sym
    have cor := (state_iff r s).mpr ⟨probe_bridge sym,ea⟩
    refine ⟨(coherent_iff r s).mpr cor,?_⟩
    intro x y u v uv
    obtain ⟨i,xi⟩ := m.1 x
    obtain ⟨j,yj⟩ := m.1 y
    exact (cor.2 xi yj uv).trans (n.2.2 xi yj v).symm
  rintro ⟨coh,output⟩
  refine ⟨⟨coh.1.left,coh.1.right,?_⟩,coh.2.1⟩
  intro x y i j xi yj u
  obtain ⟨v,uv⟩ := coh.1.left u
  exact (coh.2.2.1.2 xi yj uv).trans (output i j u v uv).symm

theorem br_same_actions (h : br_law Q e f o) (one : rl_once Q e o)
    (k : br_law Q a b c) (two : rl_once Q a c) :
    let A := br_table Q e f o
    let B := br_table Q a b c
    (∀ D, Transport A D ↔ Transport B D) ∧
    (∀ M N, LinkedPair A M N ↔ LinkedPair B M N) :=
  ⟨fun D => (br_symmetry h one D).trans (br_symmetry k two D).symm,
   fun M N => (br_paired h one M N).trans (br_paired k two M N).symm⟩

/-- The opposite point is another admissible normalized mark.
    The label on the origin distinguishes the two tables directly. -/
theorem br_opposite (h : br_law Q e f o) (rep : rl_round Q e o) :
    let A := br_table Q e f o
    ∃ a b, let B := br_table Q a b o
      Radial Q e a ∧ IntrinsicSum Q a e o ∧ Q a e ∧ a≠e ∧
      br_law Q a b o ∧ rl_round Q a o ∧
      (∀ x, A o x e ∧ B o x a ∧ ¬ B o x e) ∧ ¬ Agree A B ∧
      (∀ D, Transport A D ↔ Transport B D) ∧
      (∀ M N, LinkedPair A M N ↔ LinkedPair B M N) ∧
      ∃ D, Transport A D ∧ D e a ∧ CoherentMove D Q Q e a A B := by
  intro A
  have one := br_once_of h rep
  obtain ⟨i,r⟩ := br_realizes h one
  have p := r.spine
  obtain ⟨anc,comm⟩ := (commute_presents p).mp r.presents
  have ab : Abelian Q e i := (commute_abelian p).mp comm
  obtain ⟨z,a,oz,ra,sum,ae⟩ := id anc
  have zo := p.pin oz
  subst z
  have ne : a≠e := fun eq => prc_free p anc ab e (eq ▸ ae)
  have normal : Normal Q a := ⟨o,e,p.origin,negate_reverse p sum,p.symmetric ae⟩
  obtain ⟨_,p'⟩ := remark_spine p ra (normal_live p normal)
  obtain ⟨D,sd,ea⟩ := normal_probe p anc ab normal
  have m := (br_symmetry h one D).mpr sd
  obtain ⟨b,k,t⟩ := (br_unit_orbit h rep a o).mpr ⟨rfl,fun u => p'.axis u,D,m,ea⟩
  have two := br_once_of k t
  obtain ⟨_,_,u⟩ := br_single h one
  obtain ⟨_,_,v⟩ := br_single k two
  have same := br_same_actions h one k two
  refine ⟨a,b,ra,sum,ae,ne,k,t,?_,fun eq => ne ((br_unit_iff h one k two).2.mp eq).symm,
    same.1,same.2,D,m,ea,((br_coherent h one k two D).mp ⟨m,ea⟩).1⟩
  exact fun x => ⟨u.1.1 x,v.1.1 x,fun hit => ne (datum_functional v.datum _ _ _ _ (v.1.1 x) hit)⟩

#print axioms br_coherent
#print axioms br_same_actions
#print axioms br_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
