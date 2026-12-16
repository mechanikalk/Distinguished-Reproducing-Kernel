import ThirdLabSymmetry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)
open NativeIncidenceDiagram (Area)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest
open Positive ScriptSign
open ReversalAxis

namespace Twelve
open Concise.ThirdLab Concise.ThirdLab.Spot
variable {x y z k : Spot} {U V : Spot → Spot → Prop}

theorem symm (x y : Spot) (h : hit x y) : hit y x :=
  (edge_symm y x).trans h

theorem bit_eq {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (Bool.noConfusion (h.mpr rfl))
  · exact False.elim (Bool.noConfusion (h.mp rfl))
  · rfl

theorem same_bit : Same hit k x y ↔ edge x k = edge y k := by
  constructor
  · exact fun h => bit_eq (h k (.inl rfl))
  intro h t rt
  have eq := radial_eq rt
  subst t
  unfold hit
  rw [h]

theorem parallel : Generation.Parallel hit shiftGraph := by
  refine ⟨fun _ => ⟨_,rfl⟩, fun y => ⟨slide y,slide_twice y⟩,?_⟩
  intro k x y u v _ xu yv
  unfold shiftGraph at xu yv
  subst u v
  apply same_bit.trans
  refine Iff.trans ?_ same_bit.symm
  rw [edge_slide,edge_slide]
  exact ⟨congrArg (toggle k),fun h => (toggle_twice k _).symm.trans
    ((congrArg (toggle k) h).trans (toggle_twice k _))⟩

theorem shift : ex_shift hit A0 A1 shiftGraph := by
  refine ⟨parallel,rfl,?_⟩
  intro x y xy
  unfold shiftGraph at xy
  subst y
  exact (slide_flip x).imp id (fun h => ⟨_,.inl rfl,h⟩)

theorem recurrence : rg_recur hit shiftGraph :=
  fun x xx => (slide_not_fix x xx).elim

theorem loses (x : Spot) : ∃ k, hit x k ∧ ¬ hit (slide x) k := by
  cases x
  · exact ⟨A1,rfl,miss rfl⟩
  · exact ⟨A0,rfl,miss rfl⟩
  · exact ⟨A0,rfl,miss rfl⟩
  · exact ⟨A1,rfl,miss rfl⟩
  · exact ⟨A1,rfl,miss rfl⟩
  · exact ⟨A0,rfl,miss rfl⟩
  · exact ⟨A0,rfl,miss rfl⟩
  · exact ⟨A1,rfl,miss rfl⟩
  · exact ⟨A2,rfl,miss rfl⟩
  · exact ⟨A0,rfl,miss rfl⟩
  · exact ⟨A0,rfl,miss rfl⟩
  · exact ⟨A2,rfl,miss rfl⟩

/-- Even a requirement for an actual loss and recovery at every label
holds. The shift is a two-cycle on each of its orbits. -/
theorem recovers (x : Spot) :
    ∃ y k, shiftGraph x y ∧ shiftGraph y x ∧ hit x k ∧ ¬ hit y k := by
  obtain ⟨k,xk,missk⟩ := loses x
  exact ⟨slide x,k,rfl,slide_twice x,xk,missk⟩

theorem localTurn (x : Spot) (_ : hit x A0) :
    ∃ a D, Bridge hit hit D ∧ D x a ∧ Aligned hit A0 a := by
  obtain ⟨D,d,_,xe⟩ := toMark x
  exact ⟨A0,D,d,xe,alignedSelf A0⟩

theorem overlap : co_overlap hit cycleGraph Eq := by
  obtain ⟨k,ck,_⟩ := common C0 C0
  exact ⟨A0,C0,C0,k,⟨B0,⟨B0,rfl,rfl⟩,⟨C0,rfl,rfl⟩⟩,
    ⟨C0,⟨B0,rfl,rfl⟩,⟨C0,rfl,rfl⟩⟩,ck,ck⟩

theorem keeper : rg_keep hit A0 A1 cycleGraph := by
  intro a ra
  have eq := radial_eq ra
  subst a
  right
  refine ⟨Eq,Eq,sc_refl _,overlap,?_⟩
  intro z keep
  exact dominates0 z fun t et => keep t t et ⟨t,rfl,rfl⟩

theorem products :
    ∀ D H, sc_pair hit D D → sc_pair hit H H →
      let T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ hit x t ∧ hit z t := by
  intro D H d h T J
  have dd := motionSelf d A0
  have hh := motionSelf h A0
  have jj : J A0 A0 := ⟨A0,hh,.inl ⟨A0,A0,dd,dd,hh⟩⟩
  exact ⟨A0,A0,A0,A1,jj,jj,rfl,rfl⟩

theorem fails : ¬ rdr_datum hit := by
  rintro ⟨_,e,o,M,⟨_,_,_,f,_,_,_,_,seen,_⟩,_⟩
  obtain ⟨x,ex,fx,nx⟩ := hidden e f
  exact nx (seen x ex fx)

/-- Every conjunct in rdr_datum other than visibility, together with
a witness against visibility for *every* possible choice of marks. -/
theorem counterexample :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (M D : X → X → Prop),
      (∀ U H, sc_pair Q U U → sc_pair Q H H →
        let T := fun x y => ∃ a b, U a x ∧ U b y ∧ H a b
        let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
        ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ∧
      (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
      (∀ x, Q x e → ∃ a G, Bridge Q Q G ∧ G x a ∧ Aligned Q e a) ∧
      sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rg_keep Q e o D ∧ rg_recur Q M ∧
      (∀ x, ∃ y k, M x y ∧ M y x ∧ Q x k ∧ ¬ Q y k) ∧
      (∀ i j, ∃ x, sx_quiet Q i x ∧ sx_quiet Q j x ∧ ¬ Origin Q x) ∧
      ¬ rdr_datum Q :=
  ⟨Spot,hit,A0,A1,C0,shiftGraph,cycleGraph,products,symm,shift,localTurn,
    quiet_of_miss (miss rfl),rotBridge,rfl,keeper,recurrence,recovers,hidden,fails⟩

#print axioms symm
#print axioms bit_eq
#print axioms same_bit
#print axioms parallel
#print axioms shift
#print axioms recurrence
#print axioms loses
#print axioms recovers
#print axioms localTurn
#print axioms overlap
#print axioms keeper
#print axioms products
#print axioms fails
#print axioms counterexample
end Twelve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

