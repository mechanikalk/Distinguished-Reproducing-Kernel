import ReturnFocusPath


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

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E O A B Z : Y}

theorem fc_edge_map (g : Bridge Q R G) (edge : rs_edge Q M N D) :
    rs_edge R (ir_push G M) (ir_push G N) (ir_push G D) := by
  obtain ⟨x,y,z,w,xy,⟨a,xa,az⟩,⟨b,yb,bw⟩,zw⟩ := edge
  obtain ⟨X',xx⟩ := g.left x
  obtain ⟨Y',yy⟩ := g.left y
  obtain ⟨Z',zz⟩ := g.left z
  obtain ⟨W',ww⟩ := g.left w
  obtain ⟨A',aa⟩ := g.left a
  obtain ⟨B',bb⟩ := g.left b
  exact ⟨X',Y',Z',W',(g.edge xx yy).mp xy,⟨A',⟨x,a,xx,aa,xa⟩,a,z,aa,zz,az⟩,
    ⟨B',⟨y,b,yy,bb,yb⟩,b,w,bb,ww,bw⟩,(g.edge zz ww).mp zw⟩

theorem fc_path_map (g : Bridge Q R G) (de : G e E) (da : G a A)
    (db : G b B) (h : fc_path Q e a b D) : fc_path R E A B (ir_push G D) := by
  obtain ⟨U,V,z,u,d,ez,bz,ba⟩ := h
  obtain ⟨w,zw⟩ := g.left z
  exact ⟨_,_,w,ir_pair g u,ir_pair g d,⟨e,z,de,zw,ez⟩,⟨b,z,db,zw,bz⟩,b,a,db,da,ba⟩

theorem fc_targets_map (g : Bridge Q R G) (de : G e E) (dz : G o O)
    (pin : DistinctAxis Q e) (sep : ∀ a b, SameRow R a b → a=b)
    (h : fc_targets Q e o) : fc_targets R E O := by
  intro A H ra rh
  obtain ⟨a,aa,_,xa⟩ := g.flip.ray de ra
  obtain ⟨t,tt,_,xt⟩ := g.flip.ray de rh
  rcases h a t xa xt with eq|eq|⟨b,k,D,C,d,c,edge⟩
  · subst a
    exact .inl (sep _ _ (g.same_row aa dz))
  · subst t
    exact .inr (.inl (sep _ _ (g.same_row tt dz)))
  obtain ⟨B,bb⟩ := g.left b
  obtain ⟨J,kj⟩ := g.left k
  refine .inr (.inr ⟨B,J,_,_,fc_path_map g de aa bb d,fc_path_map g de tt kj c,?_⟩)
  rintro rfl rfl
  exact fc_edge_map g (edge (pin (.inl rfl) (g.flip.same_row bb de))
    (pin (.inl rfl) (g.flip.same_row kj de)))

#print axioms fc_edge_map
#print axioms fc_path_map
#print axioms fc_targets_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
