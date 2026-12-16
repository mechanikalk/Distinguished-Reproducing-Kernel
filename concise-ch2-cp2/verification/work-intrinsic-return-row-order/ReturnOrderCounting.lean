import ReturnOrderCount
import ReturnOrderStrict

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
theorem roc_nonnegative (w : rw_marked Q e o f M D P) (h : rc_count Q e o a) :
    ro_real_square Q e o a :=
  h (ro_real_square Q e o) (fun _ r => ro_transport w ro_zero (am_rev r))
    (fun _ _ u s => ro_add w u (ro_unit w).1 s)

theorem roc_live (w : rw_marked Q e o f M D P) (h : rc_count Q e o a)
    (s : IntrinsicSum Q a e b) : ¬ SameRow Q b o :=
  (ro_rise w (roc_nonnegative w h) (ro_unit w) s).2

theorem roc_next (w : rw_marked Q e o f M D P) (s : IntrinsicSum Q a e b) :
    ro_less Q e o a b := ⟨e,ro_unit w,s⟩

theorem roc_gap (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) : ro_less Q e o x y ↔
      ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q x d y := by
  have zero := (an_group w).reversible.zero (ra_origin w)
  have equal {a b d} (s : IntrinsicSum Q a d b) (z : SameRow Q d o) :
      SameRow Q a b := (an_group w).single (zero a).2 ((ag_rows w am_refl z am_refl).mp s)
  constructor
  · intro p
    obtain ⟨d,hd,t|t⟩ := rc_distance w hx hy
    · exact ⟨d,hd,fun z => ro_strict w p (equal t z),t⟩
    exact (ro_reverse w p ⟨d,⟨roc_nonnegative w hd,fun z =>
      ro_strict w p (am_rev (equal t z))⟩,t⟩).elim
  rintro ⟨d,hd,n,t⟩
  exact ⟨d,⟨roc_nonnegative w hd,n⟩,t⟩

theorem roc_discrete (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (s : IntrinsicSum Q x e z) : ro_less Q e o x y ↔ SameRow Q z y ∨ ro_less Q e o z y := by
  constructor
  · intro p
    obtain ⟨d,hd,nd,t⟩ := (roc_gap w hx hy).mp p
    obtain ⟨u,hu,v⟩ := (rc_cases hd).resolve_left nd
    obtain ⟨b,zb⟩ := (an_group w).reversible.total z u
    have by' := (an_group w).single (az_rotate w s (an_swap w v) zb) t
    have zy := (ag_rows w am_refl am_refl by').mp zb
    rcases ro_cases w u with r|r
    · exact .inl ((an_group w).single (((an_group w).reversible.zero (ra_origin w) z).2)
        ((ag_rows w am_refl r am_refl).mp zy))
    exact .inr ⟨u,⟨roc_nonnegative w hu,r⟩,zy⟩
  exact fun h => h.elim (ro_lt_rows w (roc_next w s) am_refl) (ro_trans w (roc_next w s))

#print axioms roc_nonnegative
#print axioms roc_live
#print axioms roc_next
#print axioms roc_gap
#print axioms roc_discrete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
