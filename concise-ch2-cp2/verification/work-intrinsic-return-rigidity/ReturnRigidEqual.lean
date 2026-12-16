import ReturnBasisEntry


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
/-- Coincident reference names force the whole relation to be full.
    The disjoint alternative in the radial test would force a moving
    row. Eliminating that alternative leaves an actual equality. -/
theorem rr_equal (h : rb_constraints Q e o) (eq : e=o) : ∀ x y, Q x y := by
  subst o
  have ne := rb_shift_live h.1 h.2.1
  have loop : Q e e := by
    obtain ⟨_,_,p,ae,hit,ee,_⟩ := h.2.1
    exact (((p.compare ne ae ee).mpr ident e (.inl rfl)).mp hit)
  have pin (a : X) (ra : Radial Q e a) : e=a := by
    apply ra.resolve_right
    intro miss
    rcases rb_shift_partner ne h.2.2.1 ra with rfl|⟨M,N,p,ea⟩
    · exact miss ⟨_,loop,loop⟩
    have moves : ¬ ∀ x, rb_still Q x :=
      fun all => miss ⟨e,loop,(all _ _ _ p _ ea e).mp loop⟩
    exact (rb_exception h moves).2.1 rfl
  have hit (x : X) : Q x e := by
    obtain ⟨y,D,d,xy,⟨a,ra,row⟩,u,b,ue,rb,same⟩ := h.2.2.2 x
    have ey : SameRow Q e y := (pin a ra).symm ▸ row
    have near := (same e (.inl rfl)).mpr (show Q b e from pin b rb ▸ loop)
    obtain ⟨v,ev⟩ := d.1 e
    exact (d.2.2.1 xy ev).mpr ((ey v).mp ((d.2.2.1 ue ev).mp near))
  intro x z
  obtain ⟨y,D,d,xy,⟨a,ra,row⟩,_⟩ := h.2.2.2 x
  have ey : SameRow Q e y := (pin a ra).symm ▸ row
  obtain ⟨w,zw⟩ := d.1 z
  exact (d.2.2.1 xy zw).mpr ((ey w).mp (h.1 _ _ (hit w)))

/-- Every inhabited carrier admits the full degenerate relation. -/
theorem rr_full (h : ∀ x y, Q x y) (e : X) : rb_constraints Q e e := by
  have turn : rb_turn Q Q := by
    refine ⟨fun x => ⟨x,h _ _⟩,fun y => ⟨y,h _ _⟩,
      fun _ _ => ⟨fun _ => h _ _,fun _ => h _ _⟩,?_⟩
    intro M N p y v _
    obtain ⟨w,yw⟩ := p.1.1 y
    obtain ⟨t,vt⟩ := p.1.1 v
    exact ⟨w,t,yw,vt,h _ _⟩
  refine ⟨fun _ _ _ => h _ _,rb_null_shift (h _ _),?_,?_⟩
  · intro a _ ra _
    exact .inl (ra.resolve_right (fun miss => miss ⟨a,h _ _,h _ _⟩)).symm
  intro x
  exact ⟨e,Q,turn,h _ _,⟨e,.inl rfl,fun _ => Iff.rfl⟩,e,e,h _ _,.inl rfl,fun _ _ => Iff.rfl⟩

#print axioms rr_equal
#print axioms rr_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
