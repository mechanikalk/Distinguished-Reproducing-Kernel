import RowAreaBridge
import RowDepth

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

variable {p q r s n g : X}

variable {R₀ : X → X → X → X → Prop}

/-- Reversing the reciprocal twice recovers the original value,
    including the collapsed row. -/
theorem raq_recip (w : rw_marked Q e o f M D P) (r : ac_recip Q e o x y) :
    ac_recip Q e o y x := by
  rcases r with ⟨h,k⟩|t
  · exact .inl ⟨k,h⟩
  exact .inr (am_reverse w t)

/-- At the opposite point the reverse experiment reads the same
    positive powers as the compact experiment at the mark. -/
theorem raq_opposite (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (p : rgc_partner Q e o a n e z) :
    ∃ y, rgc_eval Q e o a e e y ∧ ac_recip Q e o y z := by
  obtain ⟨v,b,u,d,ne,vb,eb,pow,inv⟩ := p
  have vn := ap_unique w ne (ap_scalar w (an_axis w en).1)
  have be := an_unique w ((ag_rows w vn am_refl am_refl).mp vb) (an_swap w en)
  exact ⟨d,⟨e,u,ap_scalar w am_unit,(ag_rows w am_refl be am_refl).mp eb,pow⟩,inv⟩

/-- The compact test at just one nonzero cell recovers the stopping count. -/
theorem raq_forward_count (w : rw_marked Q e o f M D P) (r : raq_move Q e o R₀)
    (g : rf_value Q R₀ e e e z) :
    rgc_eval Q e o a e e z ↔ rd_terminal Q e o a := by
  obtain ⟨b,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.total b e
  have val := (raq_compact w r).mp g
  have p := (rgc_third w ee be).1.mpr val
  exact ⟨fun h => (rd_terminal_iff w ee be).mpr ((rgc_faithful w h p).mp am_refl),
    fun h => (rgc_third w ee ((ag_rows w am_refl am_refl
      ((rd_terminal_iff w ee be).mp h)).mpr be)).1.mpr val⟩

theorem raq_reverse_count (w : rw_marked Q e o f M D P) (r : raq_move Q e o R₀)
    (en : IntrinsicSum Q e n o) (g : rf_partner Q R₀ e n e z) :
    rgc_partner Q e o a n e z ↔ rd_terminal Q e o a := by
  obtain ⟨b,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.total b e
  have val := (raq_partner w r).mp g
  have p := (rgc_third w ee be).2.mpr val
  constructor
  · intro h
    obtain ⟨i,hi,u⟩ := raq_opposite w en h
    obtain ⟨j,hj,v⟩ := raq_opposite w en p
    have ij := ac_recip_unique w (raq_recip w u) (raq_recip w v) am_refl
    exact (rd_terminal_iff w ee be).mpr ((rgc_faithful w hi hj).mp ij)
  intro h
  have ca := am_rev ((rd_terminal_iff w ee be).mp h)
  exact (rgc_third w ee ((ag_rows w am_refl am_refl ca).mp be)).2.mpr val

#print axioms raq_recip
#print axioms raq_opposite
#print axioms raq_forward_count
#print axioms raq_reverse_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
