import ReturnGeneratedStagesInduction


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
open Concise.FieldModel Concise.FieldModel.Ordered

/-- Build a common image of each generated element. The ordered
    interpretations give the sign required for root uniqueness. -/
theorem ge_common (s : Start Q e f o) {G : Type} [Base G] (g : ge_induction G)
    {P W : G → X → Prop} (m : ge_ordered Q e f o P) (k : ge_ordered Q e f o W) :
    ∀ a, ∃ x, P a x ∧ W a x ∧ cb_constructible Q e f o x := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  refine g (fun a => ∃ x, P a x ∧ W a x ∧ cb_constructible Q e f o x)
    ⟨o,ge_zero m.1,ge_zero k.1,cb_zero⟩ ⟨e,ge_one m.1,ge_one k.1,cb_one⟩ ?_ ?_ ?_ ?_ ?_
  · rintro a b ⟨x,mx,kx,cx⟩ ⟨y,my,ky,cy⟩
    obtain ⟨i,mi⟩ := m.1.1 (a+b)
    obtain ⟨j,kj⟩ := k.1.1 (a+b)
    have u := ge_plus m.1 mx my mi
    have v := ge_plus k.1 kx ky kj
    exact ⟨i,mi,(p.incidence.single p.moves v u) ▸ kj,cb_add cx cy u⟩
  · rintro a ⟨x,mx,kx,cx⟩
    obtain ⟨i,mi⟩ := m.1.1 (-a)
    obtain ⟨j,kj⟩ := k.1.1 (-a)
    have u := ge_neg m.1 mx mi
    have v := ge_neg k.1 kx kj
    have eq := (Seed.moves p.incidence p.moves).cancel p.origin v u
    exact ⟨i,mi,eq ▸ kj,cb_neg cx u⟩
  · rintro a b ⟨x,mx,kx,cx⟩ ⟨y,my,ky,cy⟩
    obtain ⟨i,mi⟩ := m.1.1 (a*b)
    obtain ⟨j,kj⟩ := k.1.1 (a*b)
    have u := ge_times m.1 mx my mi
    have v := ge_times k.1 kx ky kj
    exact ⟨i,mi,(p.incidence.rays.single v u) ▸ kj,cb_mul cx cy u⟩
  · rintro a ⟨x,mx,kx,cx⟩ nz
    obtain ⟨i,mi⟩ := m.1.1 (Base.inv a)
    obtain ⟨j,kj⟩ := k.1.1 (Base.inv a)
    have u := ge_times m.1 mx mi (show P (a * Base.inv a) e by rw [Base.mulI nz]; exact ge_one m.1)
    have v := ge_times k.1 kx kj (show W (a * Base.inv a) e by rw [Base.mulI nz]; exact ge_one k.1)
    have live := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr u) p.unit).1
    exact ⟨i,mi,(p.cancel_right live (ab v) (ab u)) ▸ kj,cb_inv cx u⟩
  rintro a ⟨x,mx,kx,cx⟩ pos
  obtain ⟨i,mi⟩ := m.1.1 a
  obtain ⟨j,kj⟩ := k.1.1 a
  have u := ge_times m.1 mi mi mx
  have v := ge_times k.1 kj kj kx
  have eq := ordered_heat_root_unique p ab (k.2 kj pos) (m.2 mi pos) v u
  exact ⟨i,mi,eq ▸ kj,cb_root cx (m.2 mi pos) u⟩

theorem ge_agree (s : Start Q e f o) (n : Nat)
    {P W : series.At n → X → Prop} (m : ge_ordered Q e f o P) (k : ge_ordered Q e f o W)
    {a : series.At n} {x y : X} (i : P a x) (j : W a y) : x=y := by
  obtain ⟨z,u,v,_⟩ := ge_common s (ge_stage_induction n) m k a
  exact (ge_single m.1 i u).trans (ge_single k.1 v j)

theorem ge_generated (s : Start Q e f o) (n : Nat)
    {P : series.At n → X → Prop} (m : ge_ordered Q e f o P)
    {a : series.At n} {x : X} (i : P a x) : cb_constructible Q e f o x := by
  obtain ⟨z,u,_,c⟩ := ge_common s (ge_stage_induction n) m m a
  exact ge_single m.1 u i ▸ c

#print axioms ge_common
#print axioms ge_agree
#print axioms ge_generated
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
