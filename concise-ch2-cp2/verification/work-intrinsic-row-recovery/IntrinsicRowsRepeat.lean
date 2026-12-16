import IntrinsicRowsMove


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

/-- Only axial names have to be exact for transfer of the
    frame-independent repeat. The relation between whole
    point spaces need not be a function in either direction. -/
theorem ir_repeat (p : DistinctAxis Q e) (s : DistinctAxis R E)
    (d : Bridge Q R G) (de : G e E) (do' : G o O)
    (h : sc_repeat Q e o) : sc_repeat R E O := by
  intro A rA
  obtain ⟨a,da,_,ra⟩ := d.flip.ray de rA
  rcases h a ra with eq|⟨M,N,m,all⟩
  · subst a
    exact .inl (s rA (d.same_row do' da)).symm
  refine .inr ⟨_,_,ir_pair d m,?_⟩
  intro H J g B
  obtain ⟨b,db⟩ := d.right B
  have n := ir_pair d.flip g
  apply (ir_at s d.flip g.1 rA da db).symm.trans
  apply (all _ _ n b).trans
  constructor
  · rintro ⟨t,u,v,et,tu,uv,row⟩
    obtain ⟨T,dt⟩ := d.left t
    obtain ⟨U,du⟩ := d.left u
    obtain ⟨V,dv⟩ := d.left v
    have ht := (ir_at s d.flip g.1 (.inl rfl) de dt).mp et
    exact ⟨T,U,V,ht,⟨_,_,dt,du,tu⟩,⟨_,_,du,dv,uv⟩,(ir_push_row d dv db).mp row⟩
  rintro ⟨T,U,V,et,tu,uv,row⟩
  obtain ⟨t,dt⟩ := d.right T
  obtain ⟨u,du⟩ := d.right U
  obtain ⟨v,dv⟩ := d.right V
  have ht := (ir_at s d.flip g.1 (.inl rfl) de dt).mpr et
  have rt := ir_axis_move p n.1 (.inl rfl) ht
  have k := (ir_at p d m.1 rt dt du).mp tu
  have l := (ir_at p d m.1 (ir_axis_move p m.1 rt k) du dv).mp uv
  exact ⟨_,_,_,ht,k,l,(ir_push_row d dv db).mpr row⟩

theorem ir_next {S : X → Prop} {T : Y → Prop} (d : Bridge Q R G)
    (h : ∀ x y, G x y → (S x ↔ T y)) (dx : G x A) (step : sx_next Q S x) :
    sx_next R T A := by
  obtain ⟨y,ny,sy,yx⟩ := step
  obtain ⟨B,dy⟩ := d.left y
  exact ⟨B,fun z => ny ((d.origin dy).mpr z),(h _ _ dy).mp sy,ir_quiet d dy dx yx⟩

theorem ir_next_iff (d : Bridge Q R G) (de : G e E) (dx : G x A) :
    sx_next Q (sx_quiet Q e) x ↔ sx_next R (sx_quiet R E) A :=
  ⟨ir_next d (fun _ _ h => ⟨ir_quiet d de h,ir_quiet d.flip de h⟩) dx,
    ir_next d.flip (fun _ _ h => ⟨ir_quiet d.flip de h,ir_quiet d de h⟩) dx⟩

#print axioms ir_repeat
#print axioms ir_next
#print axioms ir_next_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
