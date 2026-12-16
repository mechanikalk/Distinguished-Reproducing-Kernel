import ReturnGrowSelection
import ReturnGrowHistory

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
variable {N' : Y → Y → Prop} {u' v' w' : Y}

variable {n : Nat}

/-- Equality of input rows propagates through a parallel motion. -/
theorem gr_next (h : gr_base Q e o M) (s : SameRow Q x y) (xu : M x u) (yv : M y v) :
    SameRow Q u v := by
  intro t
  have test (l : ¬ Origin Q t) := (h.2.1.1.compare l xu yv).mp (fun k _ => s k) t (.inl rfl)
  exact ⟨fun g => (test (fun a => a _ (h.1 _ _ g))).mp g,
    fun g => (test (fun a => a _ (h.1 _ _ g))).mpr g⟩

/-- Transfer a path of the given length, with the target output
    specified up to its row. There is no lifting choice for all paths. -/
theorem gr_path_to (g : gr_return Q e o M) (h : gr_return R E O N') (d : Bridge Q R G)
    (de : G e E) (dx : G x u') (dy : G y v') (r : gr_path M x n y) :
    ∃ w, gr_path N' u' n w ∧ SameRow R w v' := by
  refine r (fun j z => ∀ v, G z v → ∃ w, gr_path N' u' j w ∧ SameRow R w v) ?_ ?_ v' dy
  · exact fun _ hz => ⟨_,gr_start _ _,d.same_row dx hz⟩
  intro j a b ih ab v dv
  obtain ⟨u,du⟩ := d.left a
  obtain ⟨w,p,s⟩ := ih u du
  obtain ⟨t,wt⟩ := h.1.2.1.1.total w
  obtain ⟨l,ul⟩ := h.1.2.1.1.total u
  have vl := (ex_compare (gr_exact.mp g) (gr_exact.mp h) d du dv ab ul).1.mpr de
  have tl := gr_next h.1 s wt ul
  exact ⟨_,gr_extend p wt,fun k => (tl k).trans (vl k).symm⟩

theorem gr_past_to (g : gr_return Q e o M) (h : gr_return R E O N') (d : Bridge Q R G)
    (de : G e E) (dx : G x u') (dy : G y v') (r : gr_past Q M x n y) : gr_past R N' u' n v' := by
  obtain ⟨i,z,le,p,s⟩ := r
  obtain ⟨b,db⟩ := d.left z
  obtain ⟨w,q,t⟩ := gr_path_to g h d de dx db p
  exact ⟨i,w,le,q,fun k => (t k).trans ((ir_push_row d db dy).mp s k)⟩

/-- One correspondence works simultaneously for every finite history,
    both signed comparisons, both readings and the recovered operations. -/
theorem gr_select (g : gr_return Q e o M) (h : gr_return R E O N')
    (d : Bridge Q R G) :
    ∃ H, Bridge Q R H ∧ H e E ∧ H o O ∧
      ir_carry_ops H Q R e E ∧
      (∀ sign, ir_carry H (Dual Q e sign) (Dual R E sign) ∧
        ir_carry H (Projective.quadrance Q e sign) (Projective.quadrance R E sign) ∧
        ir_carry H (Projective.spread Q e sign) (Projective.spread R E sign)) ∧
      (∀ x y u v, H x u → H y v → Radial Q e x → (M x y ↔ N' u v)) ∧
      (∀ x y u v n, H x u → H y v → (gr_past Q M x n y ↔ gr_past R N' u n v)) := by
  obtain ⟨D,_,b,ea,ob,ops,k,_,step⟩ := gr_dilate_carry (gr_exact.mp g) (gr_exact.mp h) d
  exact ⟨_,b,ea,ob,ops,k,step,fun _ _ _ _ _ dx dy =>
    ⟨gr_past_to g h b ea dx dy,gr_past_to h g b.flip ea dx dy⟩⟩

#print axioms gr_next
#print axioms gr_path_to
#print axioms gr_past_to
#print axioms gr_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
