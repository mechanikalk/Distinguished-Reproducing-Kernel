import IntrinsicRowsBase
import IntrinsicRowsAcross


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

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E F O A B C J L P U V W : Y}

theorem ir_shift (d : Bridge Q R G) (de : G e E) (do' : G o O) (h : sc_shift Q e o) :
    sc_shift R E O := by
  obtain ⟨T,a,t,ao,ae,oe,all⟩ := h
  obtain ⟨A,da⟩ := d.left a
  refine ⟨_,A,ir_parallel d t,⟨a,o,da,do',ao⟩,(d.edge da de).mp ae,⟨o,e,do',de,oe⟩,?_⟩
  intro B
  obtain ⟨x,dx⟩ := d.right B
  obtain ⟨M,y,m,ox,ey,xy⟩ := all x
  obtain ⟨C,dy⟩ := d.left y
  exact ⟨_,C,ir_parallel d m,⟨o,x,do',dx,ox⟩,⟨e,y,de,dy,ey⟩,⟨x,y,dx,dy,xy⟩⟩

theorem ir_quiet (d : Bridge Q R G) (de : G e E) (dx : G x A)
    (h : sx_quiet Q e x) : sx_quiet R E A := by
  intro T rt hit
  obtain ⟨t,dt,_,r⟩ := d.flip.ray de rt
  exact h t r ((d.edge dx dt).mpr hit)

theorem ir_base_map (d : Bridge Q R G) (de : G e E) (do' : G o O)
    (g : ir_base Q e o) : ir_base R E O := by
  obtain ⟨sym,zero,sh,turn,test⟩ := g
  refine ⟨ir_push_sym d sym,(d.origin do').mp zero,ir_shift d de do' sh,
    ir_orientation d sym de turn,?_⟩
  intro A
  obtain ⟨x,dx⟩ := d.right A
  rcases test x with ⟨t,r,hit⟩|q
  · obtain ⟨T,dt,_,rt⟩ := d.ray de r
    exact .inl ⟨T,rt,(d.edge dx dt).mp hit⟩
  exact .inr (ir_quiet d de dx q)

theorem ir_axis_move (p : DistinctAxis Q e) (m : LineMotion Q M)
    (rx : Radial Q e x) (xy : M x y) : Radial Q e y := by
  obtain ⟨t,r,row⟩ := (m.2.2 xy e).mp ⟨_,rx,fun _ => Iff.rfl⟩
  exact (p r (fun a => (row a).symm)).symm ▸ r

theorem ir_at (p : DistinctAxis Q e) (d : Bridge Q R G) (m : LineMotion Q M)
    (rx : Radial Q e x) (dx : G x A) (dy : G y B) :
    ir_push G M A B ↔ M x y := by
  constructor
  · rintro ⟨u,v,du,dv,uv⟩
    have eq : u=x := p rx (d.flip.same_row du dx)
    subst u
    have r := ir_axis_move p m rx uv
    exact (p r (d.flip.same_row dy dv)).symm ▸ uv
  exact fun h => ⟨_,_,dx,dy,h⟩

#print axioms ir_shift
#print axioms ir_quiet
#print axioms ir_base_map
#print axioms ir_axis_move
#print axioms ir_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
