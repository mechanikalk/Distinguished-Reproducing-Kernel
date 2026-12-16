import ReturnTriangleReadout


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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

theorem tg_side_iff (d : Bridge Q R T) {b : Bool}
    (m : ir_carry T (Projective.spread Q e b) (Projective.spread R E b))
    (a : T x x') (c : T y y') (g : T u u') (k : T v v') :
    tg_side Q e b x y u v ↔ tg_side R E b x' y' u' v' := by
  constructor
  · rintro ⟨t,i,j⟩
    obtain ⟨_,l⟩ := d.left t
    exact ⟨_,(m a c l).mp i,(m g k l).mp j⟩
  rintro ⟨t,i,j⟩
  obtain ⟨_,l⟩ := d.right t
  exact ⟨_,(m a c l).mpr i,(m g k l).mpr j⟩

theorem tg_pull (d : Bridge Q R T) (m : ir_carry T K C)
    (a : T x x') (c : T y y') (g : T u u') (k : T v v')
    (eq : ∀ z, C x' y' z ↔ C u' v' z) : ∀ z, K x y z ↔ K u v z := by
  intro z
  obtain ⟨_,l⟩ := d.left z
  exact (m a c l).trans ((eq _).trans (m g k l).symm)

theorem tg_echo (d : Bridge Q R T) (m : ir_carry T K C)
    (a : T x x') (c : T y y') (g : T u u') (k : T v v')
    (j : nx_echo K x y u v) : nx_echo C x' y' u' v' := by
  obtain ⟨z,b,r⟩ := j
  obtain ⟨_,l⟩ := d.left z
  exact ⟨_,(m a c l).mp b,r.imp (m g k l).mp (m k g l).mp⟩

theorem tg_bridge (d : Bridge Q R T) (o₁ : T o O)
    (k : ir_carry T K C) (l : ir_carry T L D')
    (m : ∀ i, ir_carry T (Projective.spread Q e i) (Projective.spread R E i))
    (r : tg_readout R E O C D') : tg_readout Q e o K L := by
  constructor
  · intro x y u v p q a b
    obtain ⟨_,s⟩ := d.left x
    obtain ⟨_,t⟩ := d.left y
    obtain ⟨_,j⟩ := d.left u
    obtain ⟨_,w⟩ := d.left v
    have same := r.1 _ _ _ _ ((tg_side_iff d (m true) o₁ s o₁ j).mp p)
      ((tg_side_iff d (m true) o₁ t o₁ w).mp q) ((tg_side_iff d (m true) s t j w).mp a)
      ((tg_side_iff d (m false) s t j w).mp b)
    rcases same with h|h
    · exact .inl ⟨tg_pull d k s t j w h.1,tg_pull d l s t j w h.2⟩
    exact .inr ⟨tg_pull d k s t w j h.1,tg_pull d l s t w j h.2⟩
  intro b
  obtain ⟨x,y,z,rad,side,n,miss⟩ := r.2 b
  obtain ⟨_,s⟩ := d.right x
  obtain ⟨_,t⟩ := d.right y
  obtain ⟨_,j⟩ := d.right z
  refine ⟨_,_,_,?_,(tg_side_iff d (m b) s t s j).mpr side,
    fun u => n ((tg_side_iff d (m (!b)) s t s j).mp u),?_⟩
  · intro i
    obtain ⟨a,c,p,q⟩ := rad i
    exact ⟨(tg_side_iff d (m i) o₁ s o₁ s).mpr a,(tg_side_iff d (m i) o₁ t o₁ j).mpr c,
      (tg_side_iff d (m i) s t s t).mpr p,(tg_side_iff d (m i) s j s j).mpr q⟩
  intro hit
  apply miss
  cases b
  · exact tg_echo d k s t s j hit
  exact tg_echo d l s t s j hit

#print axioms tg_side_iff
#print axioms tg_pull
#print axioms tg_echo
#print axioms tg_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
