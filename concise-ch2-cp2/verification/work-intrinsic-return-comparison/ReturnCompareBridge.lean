import ReturnCompareBase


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



/-- Iteration of the diagonal carries across a relation even when
    some table rows have several names. -/
theorem rv_bridge_tick (d : Bridge Q R T) (m : ir_carry T K C)
    (u : T x x') (tick : rv_tick K x) : rv_tick C x' := by
  intro V base step
  apply tick (fun i => ∀ j, T i j → V j) _ _ x' u
  · intro o e row j ej
    obtain ⟨b,ob⟩ := d.left o
    apply base b j
    intro v
    obtain ⟨y,yv⟩ := d.right v
    exact (m ob yv ej).mp (row y)
  intro a b ih ab j bj
  obtain ⟨k,ak⟩ := d.left a
  exact step k j (ih k ak) ((m ak ak bj).mp ab)

/-- To compare all upper tests it suffices that each member on
    either side has some matching member on the other side. -/
theorem rv_bridge_reply (d : Bridge Q R T) (m : ir_carry T K C)
    (l : ∀ x, U x → ∃ y, T x y ∧ V y) (r : ∀ y, V y → ∃ x, T x y ∧ U x)
    (law : (∃ b, rv_top K U b) → rv_reply K U)
    (bound : ∃ b, rv_top C V b) : rv_reply C V := by
  have top {b c} (bc : T b c) : rv_top K U b ↔ rv_top C V c := by
    constructor
    · intro up y vy
      obtain ⟨x,xy,ux⟩ := r y vy
      exact (ir_precedes_map d m xy bc).mp (up x ux)
    intro up x ux
    obtain ⟨y,xy,vy⟩ := l x ux
    exact (ir_precedes_map d m xy bc).mpr (up y vy)
  obtain ⟨c,up⟩ := bound
  obtain ⟨b,bc⟩ := d.right c
  obtain ⟨x,reply⟩ := law ⟨b,(top bc).mpr up⟩
  obtain ⟨y,xy⟩ := d.left x
  refine ⟨y,?_⟩
  intro v
  obtain ⟨u,uv⟩ := d.right v
  exact (ir_precedes_map d m xy uv).symm.trans ((reply u).trans (top uv))

theorem rv_bridge_closed (d : Bridge Q R T) (m : ir_carry T K C)
    (law : rv_closed K) : rv_closed C := by
  intro V
  apply rv_bridge_reply (U:=fun x => ∃ y, T x y ∧ V y) d m (fun _ ux => ux) _ (law _)
  intro y vy
  obtain ⟨x,xy⟩ := d.right y
  exact ⟨x,xy,y,xy,vy⟩

theorem rv_closed_transport (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y)
    (m : ir_carry T K C) : rv_closed K ↔ rv_closed C := by
  have d : Bridge (fun _ _ => True) (fun _ _ => True) T :=
    ⟨left,right,fun _ _ => Iff.rfl⟩
  exact ⟨rv_bridge_closed d m,rv_bridge_closed d.flip (fun i j k => (m i j k).symm)⟩

/-- Only the clock indices must have unique names. Each is a
    diagonal output, including the output of the initial constant row. -/
theorem rv_bridge_pin (d : Bridge Q R T) (m : ir_carry T K C)
    (cf : ∀ x a b, C x x a → C x x b → a=b)
    (tick : rv_tick K i) (u : T i x') (v : T i y') : x'=y' := by
  obtain ⟨a,aa⟩ := tick (fun t => ∃ a, K a a t)
    (fun o _ row => ⟨o,row o⟩) (fun a _ _ k => ⟨a,k⟩)
  obtain ⟨b,ab⟩ := d.left a
  exact cf b _ _ ((m ab ab u).mp aa) ((m ab ab v).mp aa)

/-- Pull each stage back by all representatives of its members.
    A tick has only one image, so the largest radius and the new
    radius of a stage still compare with every member of that stage. -/
theorem rv_bridge_growth (d : Bridge Q R T) (m : ir_carry T K C)
    (cf : ∀ x a b, C x x a → C x x b → a=b) {S : Y → Y → Prop} (s : rv_growth C S) :
    rv_growth K (fun i x => ∃ j y, T i j ∧ T x y ∧ S j y) := by
  refine ⟨?_,?_,?_⟩
  · intro i tick
    obtain ⟨j,ij⟩ := d.left i
    obtain ⟨y,sy,top⟩ := s.1 j (rv_bridge_tick d m ij tick)
    obtain ⟨x,xy⟩ := d.right y
    refine ⟨x,⟨j,y,ij,xy,sy⟩,?_⟩
    rintro u ⟨k,v,ik,uv,sv⟩
    exact (ir_precedes_map d m uv xy).mpr (top v (rv_bridge_pin d m cf tick ik ij ▸ sv))
  · rintro i k tick step x ⟨j,y,ij,xy,sy⟩
    obtain ⟨l,kl⟩ := d.left k
    exact ⟨l,y,kl,xy,s.2.1 j l (rv_bridge_tick d m ij tick) ((m ij ij kl).mp step) y sy⟩
  intro i k tick step
  obtain ⟨j,ij⟩ := d.left i
  obtain ⟨l,kl⟩ := d.left k
  obtain ⟨y,sy,new⟩ := s.2.2 j l (rv_bridge_tick d m ij tick) ((m ij ij kl).mp step)
  obtain ⟨x,xy⟩ := d.right y
  refine ⟨x,⟨l,y,kl,xy,sy⟩,?_⟩
  rintro u ⟨t,v,it,uv,sv⟩ le
  exact new v (rv_bridge_pin d m cf tick it ij ▸ sv) ((ir_precedes_map d m xy uv).mp le)

theorem rv_bridge_return (d : Bridge Q R T) (m : ir_carry T K C)
    (cf : ∀ x a b, C x x a → C x x b → a=b)
    (law : rv_return K) : rv_return C := by
  intro S s
  refine rv_bridge_reply d m ?_ ?_ (law _ (rv_bridge_growth d m cf s))
  · rintro x ⟨i,tick,j,y,ij,xy,sy⟩
    exact ⟨y,xy,j,rv_bridge_tick d m ij tick,sy⟩
  rintro y ⟨j,tick,sy⟩
  obtain ⟨i,ij⟩ := d.right j
  obtain ⟨x,xy⟩ := d.right y
  have tk := rv_bridge_tick d.flip (fun u v w => (m u v w).symm) ij tick
  exact ⟨x,xy,i,tk,j,y,ij,xy,sy⟩

theorem rv_transport_diag (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y)
    (m : ir_carry T K C)
    (kf : ∀ x a b, K x x a → K x x b → a=b)
    (cf : ∀ x a b, C x x a → C x x b → a=b) : rv_return K ↔ rv_return C := by
  have d : Bridge (fun _ _ => True) (fun _ _ => True) T :=
    ⟨left,right,fun _ _ => Iff.rfl⟩
  exact ⟨rv_bridge_return d m cf,rv_bridge_return d.flip (fun i j k => (m i j k).symm) kf⟩

theorem rv_transport (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y)
    (m : ir_carry T K C)
    (kf : ∀ x y a b, K x y a → K x y b → a=b)
    (cf : ∀ x y a b, C x y a → C x y b → a=b) : rv_return K ↔ rv_return C :=
  rv_transport_diag left right m (fun x => kf x x) (fun x => cf x x)

#print axioms rv_bridge_tick
#print axioms rv_bridge_reply
#print axioms rv_bridge_closed
#print axioms rv_closed_transport
#print axioms rv_bridge_pin
#print axioms rv_bridge_growth
#print axioms rv_bridge_return
#print axioms rv_transport_diag
#print axioms rv_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
