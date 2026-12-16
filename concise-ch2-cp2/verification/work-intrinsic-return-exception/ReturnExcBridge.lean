import ReturnExcReturn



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


variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E O : Y}

/-- A bridge preserving all incidence transports the observed motion.
    Only names on the destination axis must be distinguished. -/
theorem ex_push_step (d : Bridge Q R G) (de : G e E) (do' : G o O)
    (s : DistinctAxis R E) (m : tr_step Q e o M) : tr_step R E O (ir_push G M) := by
  obtain ⟨p,oe,⟨f,u,v,q,uv,uf,vf⟩,alt⟩ := m
  obtain ⟨F,df⟩ := d.left f
  obtain ⟨U,du⟩ := d.left u
  obtain ⟨V,dv⟩ := d.left v
  refine ⟨ir_parallel d p,⟨o,e,do',de,oe⟩,⟨F,U,V,ir_quiet d de df q,
    ⟨u,v,du,dv,uv⟩,(d.edge du df).mp uf,(d.edge dv df).mp vf⟩,?_⟩
  rintro _ _ ⟨x,y,dx,dy,xy⟩
  rcases alt x y xy with xe|⟨a,ra,ya⟩
  · exact .inl ((d.edge dx de).mp xe)
  obtain ⟨A,da⟩ := d.left a
  exact .inr ⟨A,ir_carry_push_radial s d de da ra,(d.edge dy da).mp ya⟩

theorem ex_transport (h : ex_joint Q e o M) (d : Bridge Q R G)
    (de : G e E) (do' : G o O) (s : DistinctAxis R E) :
    ex_joint R E O (ir_push G M) := by
  obtain ⟨g,c⟩ := ex_reconstruct h
  obtain ⟨_,k⟩ := ex_marked.mpr ⟨ir_base_map d de do' g,ir_cycle_map d de do' s g c⟩
  exact ⟨k.1,ex_push_step d de do' s h.2.1,k.2.2⟩

/-- On any separated presentation, the observed motion itself gives a
    chart, regardless of repetitions among the original names. -/
theorem ex_present (h : ex_joint Q e o M) (d : Bridge Q R G)
    (de : G e E) (do' : G o O) (sep : ∀ i j, SameRow R i j → i=j) :
    tr_chart R E O (ir_push G M) :=
  tr_joint_chart (fun r n => n (sep _ _ r)) (ex_exact.mp
    (ex_transport h d de do' (fun _ r => sep _ _ r)))

theorem ex_labels (h : ex_joint Q e o M) (d : Bridge Q R G)
    (de : G e E) (s : DistinctAxis R E) (sign : Bool) :
    ir_carry G (Dual Q e sign) (Dual R E sign) :=
  ir_carry_dual (ir_iff.mp (ex_reconstruct h)).1 s d de sign

#print axioms ex_push_step
#print axioms ex_transport
#print axioms ex_present
#print axioms ex_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
