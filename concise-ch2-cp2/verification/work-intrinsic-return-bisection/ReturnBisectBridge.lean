import ReturnBisectChain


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

/-- Pull an interval family back along the bridge. To lift a half, take
    a preimage of its midpoint and keep the unchanged endpoint. -/
theorem dy_chain_pull {V' : Y → Y → Prop} (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) (chain : dy_chain R E O V') :
    dy_chain Q e o (fun x y => ∃ u v, T x u ∧ T y v ∧ V' u v) := by
  refine ⟨⟨O,E,z,g,chain.1⟩,?_,?_,?_⟩
  · rintro _ _ ⟨u,v,i,j,pair⟩
    obtain ⟨ou,uv,ve⟩ := chain.2.1 u v pair
    exact ⟨(lub_bridge_norm a b d g z i).mpr ou,(lub_bridge_norm a b d g i j).mpr uv,
      (lub_bridge_norm a b d g j g).mpr ve⟩
  · rintro _ _ _ _ ⟨u,v,i,j,uv⟩ ⟨r,t,k,l,rt⟩
    rcases chain.2.2.1 u v r t uv rt with ⟨ur,tv⟩|⟨ru,vt⟩
    · exact .inl ⟨(lub_bridge_norm a b d g i k).mpr ur,(lub_bridge_norm a b d g l j).mpr tv⟩
    exact .inr ⟨(lub_bridge_norm a b d g k i).mpr ru,(lub_bridge_norm a b d g j l).mpr vt⟩
  rintro x y ⟨u,v,i,j,uv⟩
  obtain ⟨r,t,rt,m,⟨w,uw,mw⟩,side⟩ := chain.2.2.2 u v uv
  obtain ⟨l,k⟩ := d.right m
  obtain ⟨q,h⟩ := d.right w
  have mid : dy_mid Q e x y l :=
    ⟨q,(ir_carry_plus a b d g i h k).mpr uw,(ir_carry_plus a b d g k h j).mpr mw⟩
  rcases side with left|right
  · rw [left.1,left.2] at rt
    exact ⟨x,l,⟨u,m,i,k,rt⟩,l,mid,.inl ⟨rfl,rfl⟩⟩
  rw [right.1,right.2] at rt
  exact ⟨l,y,⟨m,v,k,j,rt⟩,l,mid,.inr ⟨rfl,rfl⟩⟩

/-- Common points transfer in both directions. Their membership in the
    unit interval ensures that a common row has just one axial name. -/
theorem dy_law_forward (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) (law : dy_law Q e o) : dy_law R E O := by
  intro B chain
  obtain ⟨x,hit,only⟩ := law _ (dy_chain_pull a b d g z chain)
  obtain ⟨u,i⟩ := d.left x
  have common : dy_common R E B u := by
    intro r t rt
    obtain ⟨l,k⟩ := d.right r
    obtain ⟨m,j⟩ := d.right t
    obtain ⟨lx,xm⟩ := hit l m ⟨r,t,k,j,rt⟩
    exact ⟨(lub_bridge_norm a b d g k i).mp lx,(lub_bridge_norm a b d g i j).mp xm⟩
  refine ⟨u,common,?_⟩
  intro v hv
  obtain ⟨y,j⟩ := d.right v
  have eq : y=x := by
    apply only
    rintro _ _ ⟨r,t,k,l,rt⟩
    obtain ⟨rv,vt⟩ := hv r t rt
    exact ⟨(lub_bridge_norm a b d g k j).mpr rv,(lub_bridge_norm a b d g j l).mpr vt⟩
  obtain ⟨_,_,_,sum⟩ := (common O E chain.1).1
  exact b sum.2.2.1 (d.same_row (eq ▸ j : T x v) i)

theorem dy_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    dy_table K e ↔ dy_law R E O := by
  have a : DistinctAxis (Links K) e := (rf_again h).1.1
  obtain ⟨_,s,T,d,g⟩ := u
  constructor
  · rintro ⟨x,t,w⟩
    obtain ⟨y,i⟩ := d.left x
    have eq := s.1.spine.pin ((d.origin i).mp t)
    exact dy_law_forward a s.1.axis d g (eq ▸ i : T x O) w
  intro w
  obtain ⟨x,i⟩ := d.right O
  exact ⟨x,(d.origin i).mpr s.1.spine.origin,dy_law_forward s.1.axis a d.flip g i w⟩

#print axioms dy_chain_pull
#print axioms dy_law_forward
#print axioms dy_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
