import ReturnOrderNorm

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
/-- The Euclidean cone is pointed. Insert two square roots as the
    coordinates of a point and use anisotropy of the recovered pairing. -/
theorem ro_proper (w : rw_marked Q e o f M D P)
    (sa : ro_real_square Q e o a) (sb : ro_real_square Q e o b)
    (s : IntrinsicSum Q a b o) : SameRow Q a o ∧ SameRow Q b o := by
  obtain ⟨x,sx,xx⟩ := sa
  obtain ⟨y,sy,yy⟩ := sb
  obtain ⟨v,yf,_⟩ := am_total w (am_star_axis w sy) f
  obtain ⟨z,xv⟩ := (an_group w).reversible.total x v
  have zz := ap_formula w xv yf xv yf sx sy xx yy s
  have zo := (ah_anisotropic w zz).mp am_refl
  have empty := ((an_group w).reversible.zero (ra_origin w) o).1
  obtain ⟨xo,yo⟩ := (av_same w xv yf (am_star_axis w sx) empty am_zero_left (am_null w)).mp zo
  exact ⟨(am_zero w xx).mpr (.inl xo),(am_zero w yy).mpr (.inl yo)⟩

theorem ro_rise (w : rw_marked Q e o f M D P)
    (sa : ro_real_square Q e o a) (pb : ro_positive Q e o b)
    (s : IntrinsicSum Q a b c) : ro_positive Q e o c :=
  ⟨ro_add w sa pb.1 s,fun co => pb.2 (ro_proper w sa pb.1 ((ag_rows w am_refl am_refl co).mp s)).2⟩

theorem ro_times (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b)
    (m : am_mul Q e o a b c) : ro_positive Q e o c :=
  ⟨ro_product w pa.1 pb.1 m,aq_live w m pa.2 pb.2⟩

theorem ro_cases (w : rw_marked Q e o f M D P) (x : X) :
    SameRow Q x o ∨ ¬ SameRow Q x o := by
  rcases ag_classify w x with z|⟨k,t⟩
  · exact .inl ((am_is_zero w).mp z)
  exact .inr (fun r => ra_origin w _ ((r k).mp t))

theorem ro_pos_transfer (w : rw_marked Q e o f M D P) (p : ro_positive Q e o a)
    (ab : SameRow Q a b) : ro_positive Q e o b :=
  ⟨ro_transport w p.1 ab,fun h => p.2 (am_trans ab h)⟩

theorem ro_trichotomy (w : rw_marked Q e o f M D P) (s : am_star Q e o a a) :
    SameRow Q a o ∨ ro_positive Q e o a ∨ ∃ b, ro_positive Q e o b ∧ IntrinsicSum Q a b o := by
  rcases ro_cases w a with z|h
  · exact .inl z
  rcases rr_sign w s with p|⟨b,p,t⟩
  · exact .inr (.inl ⟨p,h⟩)
  have oo := ((an_group w).reversible.zero (ra_origin w) o).1
  exact .inr (.inr ⟨b,⟨p,fun bo =>
    h ((an_group w).cancel ((ag_rows w bo am_refl am_refl).mp (an_swap w t)) oo am_refl)⟩,t⟩)

theorem ro_difference (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a a) (sc : am_star Q e o c c)
    (s : IntrinsicSum Q a b c) : am_star Q e o b b := by
  have rb := az_diff_axis w (am_star_axis w sa) (am_star_axis w sc) s
  obtain ⟨x,_,bx,_⟩ := am_star_total w rb
  obtain ⟨u,t⟩ := (an_group w).reversible.total a x
  have uc := am_star_congr w (ap_star_add w sa bx s t) sc am_refl
  exact am_star_move w bx am_refl ((an_group w).cancel t s uc)

theorem ro_back (w : rw_marked Q e o f M D P)
    (s : IntrinsicSum Q a b c) (t : IntrinsicSum Q b d o) : IntrinsicSum Q c d a := by
  obtain ⟨r,cd⟩ := (an_group w).reversible.total c d
  have ao := ((an_group w).reversible.zero (ra_origin w) a).2
  exact (ag_rows w am_refl am_refl ((an_group w).single (az_rotate w s t cd) ao)).mp cd

#print axioms ro_proper
#print axioms ro_rise
#print axioms ro_times
#print axioms ro_cases
#print axioms ro_pos_transfer
#print axioms ro_trichotomy
#print axioms ro_difference
#print axioms ro_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
