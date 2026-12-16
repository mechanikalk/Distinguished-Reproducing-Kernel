import ReturnProdLabCases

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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}


/-- Run the comparison also with H squared. If the sense changes
both times, the transported square both commutes with and inverts
H squared. Its involutivity then settles the order of the squares. -/
theorem pl_squares (g : uc_base Q e o G) (d : sc_pair Q D D) (h : sc_pair Q H H)
    (test : ∀ A, sc_pair Q A A →
      let T := ir_push D A
      let J := fun x y => ∃ z, A z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) :
    rs_natural Q (Chain D D) (Chain H H) := by
  have s := sc_join d d
  have r := sc_join h h
  have b : Bridge Q Q D := ⟨d.1.1,d.1.2.1,fun u v => d.2.2 u v⟩
  rcases pl_cases g d h (test _ h) with ord|rev
  · intro x y u v t xu xy yt uv
    exact rs_compose ⟨s.1.1,s.1.2.1,fun u v => s.2.2 u v⟩ h ord ord xu xy yt uv
  rcases pl_cases g d r (test _ r) with ord|rev'
  · intro x y u v t xu xy yt uv
    exact ord xu xy yt uv
  have tr := ir_pair b r
  have twice : rs_natural Q (ir_push D (Chain H H)) H := by
    intro x y u v t xu xy yt uv
    exact pl_doubled d (pl_alternate h (ir_pair b h) rev) xu xy yt uv
  have square : rs_natural Q (ir_push D (Chain H H)) (Chain H H) := by
    intro x y u v t xu xy yt uv
    exact rs_compose ⟨tr.1.1,tr.1.2.1,fun u v => tr.2.2 u v⟩ h twice twice xu xy yt uv
  intro x y u v t xu xy yt uv k
  exact (uc_central g r (pl_tie r tr square rev') s xy xu uv yt k).symm

/-- No direction is specified for the transported comparison.
Even independent choices of direction on the two passes suffice. -/
theorem pl_return (p : cf_frame Q e o M) :
    (∀ D H, sc_pair Q D D → sc_pair Q H H →
      let T := fun x y => ∃ a b, D a x ∧ D b y ∧ H a b
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) ↔
    (∀ D H, sc_pair Q D D → sc_pair Q H H → co_overlap Q D H) := by
  constructor
  · intro test
    obtain ⟨sym,A,N,a,g⟩ := cf_marked.mp ⟨M,p⟩
    obtain ⟨_,_,_,_,_,trial⟩ := g.2.2.2.2
    obtain ⟨_,_,_,_,ek,_⟩ := co_ref trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
    apply (uc_before sym a g).mpr
    apply sq_units g
    intro D H d h
    have s := sc_join d d
    refine co_of_natural ⟨s.1.1,s.1.2.1,fun u v => s.2.2 u v⟩ (sc_join h h) ?_ ek
    apply pl_squares g d h
    intro B b
    obtain ⟨x,y,z,t,xy,yz,xt,zt⟩ := test D B
      ((uc_same_actions sym a g).mpr d) ((uc_same_actions sym a g).mpr b)
    obtain ⟨u,ut⟩ := a.1.2.1 t
    exact ⟨x,y,z,u,xy,yz,⟨t,ut,xt⟩,⟨t,ut,zt⟩⟩
  intro test D H d h
  obtain ⟨x,y,z,t,⟨a,⟨i,ai,ix⟩,j,aj,jy⟩,⟨b,⟨k,bk,ky⟩,l,bl,lz⟩,xt,zt⟩ :=
    (sq_return p).mpr test D H d h
  exact ⟨x,y,z,t,⟨i,ix,.inl ⟨a,j,ai,jy,aj⟩⟩,⟨k,ky,.inl ⟨b,l,bk,lz,bl⟩⟩,xt,zt⟩

#print axioms pl_squares
#print axioms pl_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

