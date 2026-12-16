import RadialGrowthBall
import RadialGrowthContact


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

variable {S : X → Prop}

theorem rg_labels (h : ir_table K) (a : X) :
    (∃ x, K x x a) ↔ ∃ y, rg_other K y a := by
  obtain ⟨_,_,_,_,_,go,back⟩ := rg_cross h
  constructor
  · rintro ⟨x,k⟩
    obtain ⟨y,_,_,_,_,_,q⟩ := go x a k
    exact ⟨y,q⟩
  rintro ⟨y,q⟩
  obtain ⟨x,_,_,_,_,_,k⟩ := back y a q
  exact ⟨x,k⟩

theorem rg_total (h : ir_table K) (x y : X) : ∃ a, K x y a := by
  obtain ⟨e,_,g,c,eq⟩ := h
  obtain ⟨a,_,k,_⟩ := (ir_read g c).2 x y
  exact ⟨a,(eq _ _ _).mpr k⟩

/-- The open ball lies below the compact diagonal of any input. -/
theorem rg_start (h : ir_table K) (ka : K x x a) (m : rg_other K y b) :
    Range.Precedes K y a := by
  obtain ⟨e,o,Y,_,_,_,_,_,_,ho,only,d,de,do',k,_,_,r,_⟩ := rg_view h
  obtain ⟨j,v,c,le,_⟩ := m
  obtain rfl := only v j c
  obtain ⟨_,dx⟩ := d.left x
  obtain ⟨_,da⟩ := d.left a
  have low := ((rg_radial h).2.2.2.1 _).mp ho x
  have ea := (Range.reflects r (r.1.1 _) ((k dx dx da).mp ka)).mpr
    ((ir_precedes_map d k do' dx).mp low)
  exact (rg_radial h).2.1 _ _ _ le ((ir_precedes_map d k de da).mpr ea)

/-- One compact step, radial closure, then the hyperbolic diagonal
    inside the open ball, followed by the same closure. -/
def rg_update (K : X → X → X → Prop) (S : X → Prop) (x : X) :=
  let T := Range.Hull K (Growth.Step K S)
  Range.Hull K (fun z => T z ∨ ∃ y, T y ∧ rg_other K y z) x

theorem rg_reach (h : ir_table K) (x : X) :
    rg_update K S x ↔ ∃ z, S z := by
  have old {z : X} (k : Range.Hull K (Growth.Step K S) z) : ∃ z, S z := by
    rcases k with ⟨a,s|⟨u,_,su,_⟩,_⟩
    · exact ⟨a,s⟩
    exact ⟨u,su⟩
  constructor
  · rintro ⟨_,t|⟨_,t,_⟩,_⟩ <;> exact old t
  rintro ⟨z,sz⟩
  obtain ⟨a,ka⟩ := rg_total h z z
  obtain ⟨b,kb⟩ := rg_total h x x
  obtain ⟨y,m⟩ := (rg_labels h b).mp ⟨x,kb⟩
  exact ⟨b,.inr ⟨y,⟨a,.inr ⟨z,z,sz,sz,ka⟩,rg_start h ka m⟩,m⟩,
    ((rg_radial h).2.2.1 x b kb).1⟩

/-- Constructively a fixed state has the same membership proposition
    everywhere. Decidability of inhabitation is unnecessary. -/
theorem rg_solutions (h : ir_table K) :
    (∀ x, S x ↔ rg_update K S x) ↔ (∀ x y, S x → S y) := by
  constructor
  · exact fun eq x y sx => (eq y).mpr ((rg_reach h y).mpr ⟨x,sx⟩)
  exact fun all x => ⟨fun sx => (rg_reach h x).mpr ⟨x,sx⟩,
    fun u => let ⟨y,sy⟩ := (rg_reach h x).mp u; all y x sy⟩

theorem rg_populated (h : ir_table K) :
    (∃ x, S x) ∧ (∀ x, S x ↔ rg_update K S x) ↔ ∀ x, S x := by
  constructor
  · exact fun ⟨⟨x,sx⟩,f⟩ y => (rg_solutions h).mp f x y sx
  intro all
  obtain ⟨e,_⟩ := rg_view h
  exact ⟨⟨e,all e⟩,(rg_solutions h).mpr (fun _ y _ => all y)⟩

#print axioms rg_labels
#print axioms rg_total
#print axioms rg_start
#print axioms rg_update
#print axioms rg_reach
#print axioms rg_solutions
#print axioms rg_populated
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
