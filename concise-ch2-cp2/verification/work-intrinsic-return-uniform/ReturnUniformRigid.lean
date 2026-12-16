import ReturnUniformFix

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


variable {P R U V A B T : X → X → Prop}

/-- Replacing a point by an arbitrary name for the same row does not
    change any projection. -/
theorem uf_rigid_names (Q : X → X → Prop) : Generation.Parallel Q (SameRow Q) := by
  refine ⟨fun x => ⟨x,fun _ => Iff.rfl⟩,fun x => ⟨x,fun _ => Iff.rfl⟩,?_⟩
  intro k x y u v _ xu yv
  exact ⟨fun h t rt => (xu t).symm.trans ((h t rt).trans (yv t)),
    fun h t rt => (xu t).trans ((h t rt).trans (yv t).symm)⟩

/-- The two rows of agreement coincide, or agreement extends to every
    input. This positive alternative does not require decidable equality. -/
theorem uf_rigid_cases (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (r : Generation.Parallel Q R)
    (xa : P x a) (xb : R x b) (ab : SameRow Q a b)
    (yc : P y c) (yd : R y d) (cd : SameRow Q c d) :
    SameRow Q x y ∨ ∀ z u v, P z u → R z v → SameRow Q u v := by
  obtain ⟨T,t,ox⟩ := uf_move g x
  obtain ⟨i,iy⟩ := t.onto y
  have loc := gr_local g
  rcases (ex_classify g.1 g.2.1 loc.1 (fun _ h => ct_partner loc h) g.2.2.2.1 i).2 with h|⟨j,ij⟩
  · subst i
    exact .inl (gr_outputs g.1 t ox iy)
  right
  have f := chain_parallel t p
  have k := chain_parallel t r
  have s := parallel_join (chain_parallel f (uf_rigid_names Q)) k
  have fix (l m : X) := uf_centred g s (x:=l) (y:=m) ⟨b,⟨a,⟨x,ox,xa⟩,ab⟩,x,ox,xb⟩
    (fun z => z j ij) (a:=i) (b:=i) ⟨d,⟨c,⟨y,iy,yc⟩,cd⟩,y,iy,yd⟩ (fun _ => Iff.rfl)
  intro z u v zu zv
  obtain ⟨l,lz⟩ := t.onto z
  obtain ⟨m,mu⟩ := k.onto u
  have lm := fix l m ⟨u,⟨u,⟨z,lz,zu⟩,fun _ => Iff.rfl⟩,mu⟩
  exact dc_parallel_row g.1 k mu ⟨z,lz,zv⟩ (fun w => (lm w).symm)

/-- Two row-distinct inputs determine a parallel motion up to rows. -/
theorem uf_rigid (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (r : Generation.Parallel Q R) (sep : ¬ SameRow Q x y)
    (xa : P x a) (xb : R x b) (ab : SameRow Q a b)
    (yc : P y c) (yd : R y d) (cd : SameRow Q c d)
    (zu : P z u) (zv : R z v) : SameRow Q u v :=
  (uf_rigid_cases g p r xa xb ab yc yd cd).resolve_left sep z u v zu zv

/-- A parallel motion moving any row fixes at most one row. -/
theorem uf_rigid_fixed (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (zu : P z u) (move : ¬ SameRow Q z u)
    (xa : P x a) (ax : SameRow Q x a) (yc : P y c) (cy : SameRow Q y c) :
    SameRow Q x y :=
  (uf_rigid_cases g (rb_null_parallel Q) p rfl xa ax rfl yc cy).resolve_right
    (fun h => move (h _ _ _ rfl zu))

#print axioms uf_rigid_names
#print axioms uf_rigid_cases
#print axioms uf_rigid
#print axioms uf_rigid_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
