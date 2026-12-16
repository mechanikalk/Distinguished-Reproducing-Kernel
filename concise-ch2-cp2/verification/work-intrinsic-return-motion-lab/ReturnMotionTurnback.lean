import ReturnMotionThree

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

theorem pmr_turnback (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (q : sx_quiet Q e f) (ee : Q e e)
    (axes : ∀ z, Radial Q e z → z=e ∨ z=o)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (ot : Q o t)
    (turn : ∀ k, Q e k → ∃ D a, Bridge Q Q D ∧ D k a ∧ (a=e ∨ a=o))
    (ey : M e y) : y=o := by
  have same {a b} (ao : Q a o) (bo : Q b o) : Same Q e a b := by
    intro w rw
    rcases axes w rw with rfl|rfl
    · exact ⟨fun h => (miss ⟨a,sym _ _ h,sym _ _ ao⟩).elim,
        fun h => (miss ⟨b,sym _ _ h,sym _ _ bo⟩).elim⟩
    exact ⟨fun _ => bo,fun _ => ao⟩
  have cover (z : X) : Same Q e z e ∨ Same Q e z t ∨ Same Q e z f := by
    rcases pmx_decide sym step q z with ⟨k,rk,zk⟩|quiet
    · rcases axes k rk with rfl|rfl
      · exact .inl (rb_shift_meet sym zk ee)
      exact .inr (.inl (same zk (sym _ _ ot)))
    exact .inr (.inr (fun w rw => ⟨fun h => (quiet w rw h).elim,fun h => (q w rw h).elim⟩))
  have ro : Radial Q e o := .inr miss
  have ry : Radial Q e y := by
    right
    rintro ⟨k,ek,yk⟩
    obtain ⟨D,a,d,ka,r⟩ := turn k ek
    obtain ⟨w,ow⟩ := d.left o
    obtain ⟨u,eu⟩ := d.left e
    obtain ⟨v,yv⟩ := d.left y
    have p := pmx_push d step.1
    have we : ir_push D M w u := ⟨o,e,ow,eu,step.2.1⟩
    have uv : ir_push D M u v := ⟨e,y,eu,yv,ey⟩
    have ua := (d.edge eu ka).mp ek
    have va := (d.edge yv ka).mp yk
    have diff (h : Same Q e w u) : False := by
      have wa : Q w a := (h _ (r.elim (fun eq => .inl eq.symm) fun eq => eq.symm ▸ ro)).mpr ua
      exact miss ⟨k,ek,(d.edge ow ka).mpr wa⟩
    have uv' : Same Q e u v := by
      rcases r with rfl|rfl
      · exact rb_shift_meet sym ua va
      exact same ua va
    exact pmr_three (Same Q e) (fun h z rz => (h z rz).symm)
      (fun h j z rz => (h z rz).trans (j z rz)) cover
      (fun h => miss ⟨t,sym _ _ ((h _ (.inl rfl)).mp ee),ot⟩)
      (fun h => q _ (.inl rfl) ((h _ (.inl rfl)).mp ee))
      (fun h => q _ ro ((h _ ro).mp (sym _ _ ot))) p.2.1
      (fun x => p.2.2 (fun z => z _ ee) x) we uv diff uv'
  exact (axes y ry).resolve_left fun eq =>
    (pmx_contact sym step q).2 _ _ ey |>.mp ee e (.inl rfl) (eq.symm ▸ ee)
#print axioms pmr_turnback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
