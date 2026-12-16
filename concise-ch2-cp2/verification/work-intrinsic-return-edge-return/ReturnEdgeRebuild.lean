import ReturnEdgePairs
import ReturnEdgeLayers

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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

theorem er_two (Q : X → X → Prop) :
    er_walk Q (fun I => sx_next Q (sx_next Q I)) (fun M => Chain M M) :=
  fun _ first step => step _ _ first

theorem er_closed (g : lm_base Q e o)
    (h : ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z) :
    ∀ z, sx_next Q (sx_next Q (Aligned Q e)) z → Aligned Q e z := by
  rintro z ⟨y,ny,ey,yz⟩
  exact h z ⟨y,ny,(er_layers g h y).2.mp ey,yz⟩

theorem er_end (g : lm_base Q e o)
    (h : ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z)
    (ez : Aligned Q e z) : sx_next Q (sx_next Q (Eq e)) z := by
  obtain ⟨_,d⟩ := g.2.2.1
  obtain ⟨f,nf,ef,fz⟩ := (er_layers g h z).1.mpr ez
  exact ⟨f,nf,⟨e,tr_live g.1 g.2.1 d,rfl,ef⟩,fz⟩

theorem er_guard_iff (g : lm_base Q e o) :
    er_guard Q e ↔ ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z := by
  refine ⟨er_direction g,?_⟩
  intro h k ek
  have ee : Aligned Q e e := ⟨e,.inl rfl,fun _ => Iff.rfl⟩
  exact ⟨_,_,er_two Q,Aligned Q e,ee,er_closed g h,fun z ez zk => er_project g ez ee zk ek⟩

/-- The two frame readings are recovered simultaneously for all
    frames and all incident columns, at the very same time. -/
theorem er_rebuild (l : lm_law Q e o) : er_trials Q e o := by
  obtain ⟨old,c⟩ := lm_marked.mp l
  have g := l.1
  have h (z : X) := (ir_angular old c z).mp
  have read := sc_square (ir_shorten old c).2
  obtain ⟨_,step⟩ := g.2.2.1
  obtain ⟨w,_,we⟩ := tr_calibrate g.2.1 step
  intro a ra
  rcases read a ra with eq|⟨M,N,m,r⟩
  · exact .inl eq
  have ea : Aligned Q e a := ⟨a,ra,fun _ => Iff.rfl⟩
  have twice := sc_double m
  obtain ⟨_,v,rfl,ev,row⟩ := (r _ _ (sc_refl Q) a).mp rfl
  obtain ⟨j,wj⟩ := twice.2.1.1 w
  refine .inr ⟨⟨j,(row j).mp ((twice.2.2 ev wj).mp (g.1 _ _ we))⟩,?_⟩
  intro k ak
  have ee : Aligned Q e e := ⟨e,.inl rfl,fun _ => Iff.rfl⟩
  refine ⟨_,_,M,N,Aligned Q e,er_two Q,m,ee,er_closed g h,
    fun _ ez zk => er_project g ez ea zk ak,?_⟩
  intro A B d
  obtain ⟨t,u,y,et,tu,ky,uy⟩ := er_positive_back g ra ak twice r A B d
  exact ⟨t,u,y,et,tu,ky,uy,er_end g h ((twice.1.2.2 tu e).mp ((d.1.2.2 et e).mp ee))⟩

#print axioms er_two
#print axioms er_closed
#print axioms er_end
#print axioms er_guard_iff
#print axioms er_rebuild
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
