import ReturnProdWindow
import ReturnProdDist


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

variable {V W A B U₁ W₁ A₁ B₁ : X → Prop}

/-- The reciprocal squared radius is A times the inverse of 1+A.
    In particular it lies below the compact squared radius. -/
theorem pm_ratio (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (p : pm_channels Q e f o V U W A B) :
    (∀ x, B x ↔ pm_mul Q e f o A W x) ∧ ∀ x, B x → A x := by
  obtain ⟨_,_,w,a,b,_,i,j,r,_⟩ := p
  have one := pm_unit_pos s
  have first (x : X) : pm_mul Q e f o (mc_point Q e f e) W x ↔ W x :=
    (pm_comm s).trans (pm_one h s w)
  have sum : ∀ x, mc_sum Q e f W (pm_mul Q e f o A W) x ↔ mc_point Q e f e x := by
    intro x
    exact (pm_sum_congr first (fun _ => Iff.rfl) x).symm.trans
      ((pm_distrib h s one a w).symm.trans
        ((pm_congr i (fun _ => Iff.rfl) x).trans (r x)))
  have eq := pm_sum_cancel h s bd w b (pm_pos s a w) (fun x => (j x).trans (sum x).symm)
  have le (x : X) (wx : W x) := (j x).mp (pm_sum_above s w b x wx)
  exact ⟨eq,fun x bx => (pm_one h s a).mp (pm_sub (fun _ z => z) le x ((eq x).mp bx))⟩

theorem pm_missing {S : Nat → X → Prop} (j : cu_history K L e f o S) :
    ∃ U, mc_pos (Links K) e f o U ∧ ¬ mc_real (Links K) e f U := by
  obtain ⟨D,_,bound,_,miss⟩ := rv_history j
  obtain ⟨U,u,_,_,real⟩ := mc_history j.2.2.1 j.1 (A := rv_seen K D) ⟨e,bound⟩
  refine ⟨U,u,fun point => ?_⟩
  obtain ⟨x,test⟩ := real.mpr point
  rcases miss x with ⟨y,hy,bad⟩|⟨y,hy,bad⟩
  · exact bad ((test x).mp (Range.reflexive j.1 x) y hy)
  exact bad ((test y).mpr hy)

/-- Every positive window in either example contains an unrepresented
    pair of comparison radii with one common comparison output. -/
theorem pm_small_gap {S : Nat → X → Prop} (j : hr_gap K L e f o S)
    (oy : NormLess (Links K) e o y) :
    ∃ V U W A B, pm_channels (Links K) e f o V U W A B ∧
      lub_upper (Links K) e f A y ∧ lub_upper (Links K) e f B y ∧
      ¬ mc_real (Links K) e f A ∧ ¬ mc_real (Links K) e f B := by
  have h := j.1.2.1
  have s := j.1.2.2.1
  have bd := (hr_fixed_iff h s j.1.1).mp j.2.1
  obtain ⟨Z,z,bad⟩ := pm_missing j.1
  obtain ⟨A,a,up,back⟩ := pm_fit h s oy z
  obtain ⟨V,U,W,B,p⟩ := (pm_compact h s bd).mpr a
  have le := (pm_ratio h s bd p).2
  obtain ⟨_,ra,rb⟩ := pm_radii_real h s bd p
  exact ⟨V,U,W,A,B,p,up,⟨up.1,fun x bx => up.2 x (le x bx)⟩,
    fun real => bad (back real),fun real => bad (back (ra.mp (rb.mpr real)))⟩

#print axioms pm_ratio
#print axioms pm_missing
#print axioms pm_small_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
