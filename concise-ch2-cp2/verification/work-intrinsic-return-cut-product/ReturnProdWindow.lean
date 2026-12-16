import ReturnProdBoundary
import ReturnProdUnique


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

variable {V W Z : X → Prop}

/-- Undo multiplication by an actual positive scalar using its actual
    inverse. No Archimedean condition is needed for this cancellation. -/
theorem pm_unscale (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U)
    (oy : NormLess Q e o y)
    (r : mc_real Q e f (pm_mul Q e f o (mc_point Q e f y) U)) :
    mc_real Q e f U := by
  have p := s.1.spine
  have fy := mc_right s (adjoint_zero p) (lub_le s oy)
  obtain ⟨a,_,_,ya,_,_⟩ := p.two_sided_inverse fy.1 (lub_live s oy)
  have oa := lub_le s (lub_pos_inv s oy ya)
  have fa := mc_right s (adjoint_zero p) oa
  have cy := mc_pos_point s (lub_le s oy)
  have ca := mc_pos_point s oa
  obtain ⟨t,ft,eq⟩ := r
  have ot : NormBelow Q e f o t := (eq o).mp (pm_pos s cy u).2
  obtain ⟨b,at'⟩ := p.product fa.1 ft.1
  have ob := pm_nonneg s oa ot at'
  have inv (x : X) := pm_point s (lub_le s oy) oa ya (t:=x)
  exact ⟨b,mc_right s (adjoint_zero p) ob,fun x =>
    (pm_undo h s cy u ca inv).symm.trans
      ((pm_congr (fun _ => Iff.rfl) eq x).trans (pm_point s oa ot at'))⟩

theorem pm_fit (h : rf_law Q e o) (s : Start Q e f o) (oy : NormLess Q e o y)
    (u : mc_pos Q e f o U) :
    ∃ B, mc_pos Q e f o B ∧ lub_upper Q e f B y ∧ (mc_real Q e f B → mc_real Q e f U) := by
  have p := s.1.spine
  have fe := adjoint_unit p
  have fo := adjoint_zero p
  obtain ⟨c,top⟩ := u.1.2.1
  obtain ⟨d,ce⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin top.1.1 fe.1
  have cd := hr_raise s ce
  have od := norm_strict_right p s.from_contact (top.2 o u.2) cd
  have fd := mc_right s fo (lub_le s od)
  have ud : lub_upper Q e f U d := ⟨fd,fun x ux =>
    norm_trans p s.from_contact (top.2 x ux) (lub_le s cd)⟩
  obtain ⟨a,_,_,da,_,_⟩ := p.two_sided_inverse fd.1 (lub_live s od)
  have oa := lub_pos_inv s od da
  have aa : lub_upper Q e f (mc_point Q e f a) a :=
    ⟨mc_right s fo (lub_le s oa),fun _ t => t⟩
  have yy : lub_upper Q e f (mc_point Q e f y) y :=
    ⟨mc_right s fo (lub_le s oy),fun _ t => t⟩
  have v := pm_pos s (mc_pos_point s (lub_le s oa)) u
  have ve : lub_upper Q e f (pm_mul Q e f o (mc_point Q e f a) U) e :=
    ⟨fe,fun _ t => t.2 e (pm_bound s aa ud (cx_ab s da))⟩
  exact ⟨_,pm_pos s (mc_pos_point s (lub_le s oy)) v,
    ⟨yy.1,fun _ t => t.2 y (pm_bound s yy ve (p.unit_right yy.1.1))⟩,
    fun real => pm_unscale h s u oa (pm_unscale h s v oy real)⟩

/-- A fixed, arbitrarily small positive window suffices. First bring
    the whole cut into the unit interval and then into the window. -/
theorem pm_window (h : rf_law Q e o) (s : Start Q e f o) (oy : NormLess Q e o y) :
    (∀ B, mc_pos Q e f o B → lub_upper Q e f B y → mc_real Q e f B) ↔
    (∀ A, mc_pos Q e f o A → mc_real Q e f A) := by
  refine ⟨?_,fun all B b _ => all B b⟩
  intro window U u
  obtain ⟨B,b,by',back⟩ := pm_fit h s oy u
  exact back (window B b by')

theorem pm_open_complete (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ B, mc_pos Q e f o B → (∃ y, lub_upper Q e f B y ∧ NormLess Q e y e) →
      mc_real Q e f B) ↔ (∀ A, mc_pos Q e f o A → mc_real Q e f A) := by
  obtain ⟨y,_,oy,ye⟩ := lub_nest_half s
  exact ⟨fun ball => (pm_window h s oy).mp (fun B b up => ball B b ⟨y,up,ye⟩),
    fun all B b _ => all B b⟩

theorem pm_window_cost (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (oy : NormLess (Links K) e o y) :
    (∀ B, mc_pos (Links K) e f o B → lub_upper (Links K) e f B y → mc_real (Links K) e f B)
      ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) :=
  (pm_window h s oy).trans (mc_all_points h s r)

#print axioms pm_unscale
#print axioms pm_fit
#print axioms pm_window
#print axioms pm_open_complete
#print axioms pm_window_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
