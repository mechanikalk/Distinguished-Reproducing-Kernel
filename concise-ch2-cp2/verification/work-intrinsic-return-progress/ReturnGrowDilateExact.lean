import ReturnGrowDilateShift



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

variable {U V : X → X → Prop}

/-- If the first action preserves incidence with itself, the transported
    displacement retains a transverse contact even with repeated names. -/
theorem gr_dilate_return (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a)
    (g : Bridge Q Q U) : ex_joint Q a o (Chain (Reverse V) (Chain M U)) := by
  obtain ⟨_,axis,turn⟩ := gr_dilate_change h d ea
  obtain ⟨p,oa,alt⟩ := gr_dilate_shift h d ea
  obtain ⟨f,x,y,q,xy,xf,yf⟩ := h.2.1.2.2.1
  obtain ⟨j,fj⟩ := g.left f
  obtain ⟨b,xb⟩ := d.2.1.1 x
  obtain ⟨c,yc⟩ := g.left y
  exact ⟨h.1,⟨p,oa,⟨j,b,c,ir_quiet g ea fj q,⟨x,xb,y,xy,yc⟩,
    ((sc_swap h.1 d).2.2 xb fj).mp xf,(g.edge yc fj).mp yf⟩,alt⟩,axis,turn⟩

/-- Admissibility at another radial mark is equivalent to a single
    common image. No motion, origin or value at the new mark is specified. -/
theorem gr_dilate_exact (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a) :
    ((∃ b N, ex_joint Q a b N) ↔ V e a) ∧
    (V e a ↔ Bridge Q Q U) ∧
    (V e a ↔ ∀ x y z, U x y → V x z → SameRow Q y z) ∧
    (V e a ↔ ex_joint Q a o (Chain (Reverse V) (Chain M U))) ∧
    (V e a → ∀ sign, ir_carry U (Dual Q e sign) (Dual Q a sign)) := by
  have accept := fun va => gr_dilate_return h d ea (gr_dilate_bridge h d ea va)
  have eq : V e a ↔ Bridge Q Q U :=
    ⟨gr_dilate_bridge h d ea,fun g => gr_dilate_match h d ea (gr_dilate_return h d ea g)⟩
  have pin : DistinctAxis Q e := (ir_iff.mp (ex_reconstruct h)).1
  have live := ex_live_e h.1 (ex_shift_of h.2.1)
  have ne := (ex_projections h).2.2.2.1
  refine ⟨⟨fun ⟨_,_,j⟩ => gr_dilate_match h d ea j,fun v => ⟨_,_,accept v⟩⟩,
    eq,⟨?_,?_⟩,⟨accept,gr_dilate_match h d ea⟩,?_⟩
  · intro va x y z xy xz
    exact ge_faithful h.1 live ne h.2.2.1 d (sc_swap h.1 d) ea va (fun _ => Iff.rfl) xy xz
  · intro all
    obtain ⟨v,ev⟩ := d.2.1.1 e
    have ra := ge_aligned live ne h.2.2.1 (d.1.aligned ea)
    exact pin ra (fun i => (all e a v ea ev i).symm) ▸ ev
  intro va
  have s : DistinctAxis Q a := fun r row => pin ((gr_dilate_ray h d ea _).mp r) row
  exact ex_labels h (eq.mp va) ea s

/-- For a paired meeting U(e) = V(b), the change of mark admits a
    return precisely when the represented squared norm b is the unit. -/
theorem gr_dilate_norm (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a)
    (ba : V b a) : (∃ i N, ex_joint Q a i N) ↔ b=e := by
  apply (gr_dilate_exact h d ea).1.trans
  refine ⟨fun va => ?_,fun eq => eq ▸ ba⟩
  exact (ir_iff.mp (ex_reconstruct h)).1 (.inl rfl)
    ((ge_rows (sc_swap h.1 d) ba va).mpr (fun _ => Iff.rfl))

#print axioms gr_dilate_return
#print axioms gr_dilate_exact
#print axioms gr_dilate_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
