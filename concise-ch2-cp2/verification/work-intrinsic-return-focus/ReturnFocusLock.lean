import ReturnFocusPath
import ReturnFocusAlgebra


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

theorem fc_path_value (p : Spine Q e f o) (anc : Anchor Q e) (h : fc_path Q e a b D) :
    SquareValue Q e f b ∧ sc_pair Q D D ∧
      ∃ d, D e d ∧ UnitFactor Q e f d ∧ Times Q e f d b a := by
  obtain ⟨U,V,z,u,g,ez,bz,ba⟩ := h
  have sq := rs_norm p anc u ez bz
  obtain ⟨d,ed⟩ := g.1.1 e
  exact ⟨sq,g,d,ed,rs_unit p anc g ed,
    sc_product p g ed (norm_square_fixed p sq).radial ba⟩

theorem fc_polar (p : Spine Q e f o) (anc : Anchor Q e) (h : fc_targets Q e o) :
    ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ b d, SquareValue Q e f b ∧ UnitFactor Q e f d ∧ Times Q e f d b a := by
  intro a ra na
  obtain ⟨b,D,w⟩ := (fc_once h ra).resolve_left fun eq => na (eq.symm ▸ p.origin)
  obtain ⟨sq,_,d,_,ud,db⟩ := fc_path_value p anc w
  exact ⟨b,d,sq,ud,db⟩

theorem fc_live (p : Spine Q e f o) (u : UnitFactor Q e f a) : ¬ Origin Q a := by
  obtain ⟨_,_,ay⟩ := u
  exact (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ay) p.unit).1

theorem fc_lock (p : Spine Q e f o) (anc : Anchor Q e)
    (h : fc_path Q e a b D) (u : UnitFactor Q e f a) :
    b=e ∧ sc_pair Q D D ∧ D e a := by
  obtain ⟨sq,m,d,ed,ud,db⟩ := fc_path_value p anc h
  obtain rfl := fc_on_unit p sq ud u db
  exact ⟨PencilMoves.cancel_factor p.incidence.rays (fc_live p u) db (p.unit_right u.radial),m,ed⟩

/-- The edge comparison is required only in the case forced by
    unitary targets. It propagates to both products at the unit. -/
theorem fc_commute (p : Spine Q e f o) (anc : Anchor Q e) (loc : ct_axis Q e o)
    (sep : ∀ a b, SameRow Q a b → a=b) (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (h : fc_targets Q e o) (ua : UnitFactor Q e f a) (ub : UnitFactor Q e f b) :
    CommutesAt Q e f a b := by
  rcases h a b ua.radial ub.radial with eq|eq|⟨i,j,D,C,x,y,w⟩
  · exact (fc_live p ua (eq.symm ▸ p.origin)).elim
  · exact (fc_live p ub (eq.symm ▸ p.origin)).elim
  obtain ⟨hi,d,ea⟩ := fc_lock p anc x ua
  obtain ⟨hj,c,eb⟩ := fc_lock p anc y ub
  have g : Bridge Q Q C := ⟨c.1.1,c.1.2.1,fun l r => c.2.2 l r⟩
  obtain ⟨t,at'⟩ := c.1.1 a
  obtain ⟨z,bz⟩ := d.1.1 b
  have row := rs_observe (fun _ _ => p.symmetric) p.origin p.unit loc rot g d (w hi hj)
    eb ea at' bz
  obtain rfl := sep _ _ row
  exact ⟨_,sc_product p d ea ub.radial bz,sc_product p c eb ua.radial at'⟩

#print axioms fc_path_value
#print axioms fc_polar
#print axioms fc_live
#print axioms fc_lock
#print axioms fc_commute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
