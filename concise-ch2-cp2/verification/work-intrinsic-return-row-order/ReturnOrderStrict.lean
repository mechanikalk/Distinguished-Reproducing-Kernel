import ReturnOrderCone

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
theorem ro_lt_rows (w : rw_marked Q e o f M D P) (h : ro_less Q e o x y)
    (xa : SameRow Q x a) (yb : SameRow Q y b) : ro_less Q e o a b := by
  obtain ⟨z,p,t⟩ := h
  exact ⟨z,p,(ag_rows w xa am_refl yb).mp t⟩

theorem ro_strict (w : rw_marked Q e o f M D P) (h : ro_less Q e o x y) : ¬ SameRow Q x y := by
  obtain ⟨z,p,t⟩ := h
  exact fun r => p.2 ((an_group w).cancel t
    (((an_group w).reversible.zero (ra_origin w) x).2) (am_rev r))

theorem ro_trans (w : rw_marked Q e o f M D P)
    (h : ro_less Q e o x y) (k : ro_less Q e o y z) : ro_less Q e o x z := by
  obtain ⟨a,p,s⟩ := h
  obtain ⟨b,r,t⟩ := k
  obtain ⟨c,ab⟩ := (an_group w).reversible.total a b
  exact ⟨c,ro_rise w p.1 r ab,az_rotate w s ab t⟩

theorem ro_reverse (w : rw_marked Q e o f M D P) (h : ro_less Q e o x y) :
    ¬ ro_less Q e o y x := fun k => ro_strict w (ro_trans w h k) am_refl

theorem ro_total (w : rw_marked Q e o f M D P)
    (sx : am_star Q e o x x) (sy : am_star Q e o y y) :
    SameRow Q x y ∨ ro_less Q e o x y ∨ ro_less Q e o y x := by
  obtain ⟨d,s⟩ := (an_group w).reversible.onto x y
  rcases ro_trichotomy w (ro_difference w sx sy s) with z|p|⟨u,p,t⟩
  · exact .inl ((an_group w).single (((an_group w).reversible.zero (ra_origin w) x).2)
      ((ag_rows w am_refl z am_refl).mp s))
  · exact .inr (.inl ⟨d,p,s⟩)
  exact .inr (.inr ⟨u,p,ro_back w s t⟩)

theorem ro_pos_iff (w : rw_marked Q e o f M D P) : ro_positive Q e o x ↔ ro_less Q e o o x := by
  have zero := (an_group w).reversible.zero (ra_origin w)
  refine ⟨fun h => ⟨x,h,(zero x).1⟩,?_⟩
  rintro ⟨u,p,s⟩
  exact ro_pos_transfer w p ((an_group w).single (zero u).1 s)

theorem ro_translate (w : rw_marked Q e o f M D P)
    (ax : IntrinsicSum Q a x u) (ay : IntrinsicSum Q a y v) :
    ro_less Q e o x y ↔ ro_less Q e o u v := by
  constructor
  · rintro ⟨d,p,s⟩
    obtain ⟨t,h⟩ := (an_group w).reversible.total u d
    exact ⟨d,p,(ag_rows w am_refl am_refl ((an_group w).assoc ax s h ay)).mp h⟩
  rintro ⟨d,p,h⟩
  obtain ⟨t,s⟩ := (an_group w).reversible.total x d
  have ty := (an_group w).cancel (az_rotate w ax s h) ay am_refl
  exact ⟨d,p,(ag_rows w am_refl am_refl ty).mp s⟩

theorem ro_dilate (w : rw_marked Q e o f M D P)
    (p : ro_positive Q e o a) (ax : am_mul Q e o a x u) (ay : am_mul Q e o a y v) :
    ro_less Q e o x y ↔ ro_less Q e o u v := by
  constructor
  · rintro ⟨d,h,t⟩
    obtain ⟨z,ad,_⟩ := am_total w (ad_axis w ax) d
    exact ⟨z,ro_times w p h ad,ag_distrib w t ax ad ay⟩
  rintro ⟨d,h,t⟩
  obtain ⟨b,rb,nb,_,_,ba,_⟩ := am_inverse w (ad_axis w ax) p.2
  have pb : ro_positive Q e o b := ⟨ro_quot w p.1 (ro_unit w).1 p.2 ba,nb⟩
  obtain ⟨i,bu,_⟩ := am_total w rb u
  obtain ⟨j,bv,_⟩ := am_total w rb v
  obtain ⟨k,bd,_⟩ := am_total w rb d
  exact ro_lt_rows w ⟨k,ro_times w pb h bd,ag_distrib w t bu bd bv⟩
    (am_rev (am_assoc w ba ax am_one_left bu)) (am_rev (am_assoc w ba ay am_one_left bv))

theorem ro_nonnegative (w : rw_marked Q e o f M D P) :
    ro_real_square Q e o x ↔ SameRow Q x o ∨ ro_less Q e o o x := by
  constructor
  · intro s
    exact (ro_cases w x).imp_right (fun n => (ro_pos_iff w).mp ⟨s,n⟩)
  exact fun h => h.elim (fun z => ro_transport w ro_zero (am_rev z))
    (fun p => ((ro_pos_iff w).mpr p).1)

#print axioms ro_lt_rows
#print axioms ro_strict
#print axioms ro_trans
#print axioms ro_reverse
#print axioms ro_total
#print axioms ro_pos_iff
#print axioms ro_translate
#print axioms ro_dilate
#print axioms ro_nonnegative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
