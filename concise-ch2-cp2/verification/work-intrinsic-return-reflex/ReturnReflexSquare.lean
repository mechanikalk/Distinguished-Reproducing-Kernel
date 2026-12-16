import ReturnReflexEquivalence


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

/-- Reproducing a single axial comparison by moving the two
    reference points equally is equivalent to one square root. -/
theorem rf_square (p : Spine Q e f o) (ab : Abelian Q e f)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e) (ra : Radial Q e a) :
    (∃ D u v, Dilation Q D ∧ D e u ∧ D b v ∧ ev_link Q a b u v) ↔
      ∃ s, Times Q e f s s a := by
  obtain ⟨_,base⟩ := ev_total_area p ab e b
  have nz := ev_live_area p ab cal base
  have rt := ev_factor p base
  obtain ⟨_,at'⟩ := p.product ra rt
  have first := area_scale_first p base (ev_radial p ra) (ev_scaled_axis p at')
  have test {D : X → X → Prop} {u v s : X} (d : Dilation Q D) (de : D e u) (db : D b v)
      (uu : Times Q e f u u s) : ev_link Q a b u v ↔ s=a := by
    obtain ⟨_,ut⟩ := p.product (d.ray de) rt
    obtain ⟨_,last⟩ := p.product (d.ray de) (product_axis ut)
    have mid := area_scale_first p base (ev_radial p (d.ray de)) (ev_scaled_axis p ut)
    have sv := (ev_scale_iff p d de).mp (show ev_apply Q D b v from ⟨v,db,fun _ => Iff.rfl⟩)
    have second := area_scale_second p ab mid sv (ev_scaled_axis p last)
    have st := p.associate uu ut last
    apply (ev_area p ab first second).trans
    exact ⟨fun eq => p.cancel_right nz st (eq ▸ at'),
      fun eq => p.incidence.rays.single at' (eq ▸ st)⟩
  constructor
  · rintro ⟨_,_,_,d,de,db,h⟩
    obtain ⟨_,uu⟩ := p.product (d.ray de) (d.ray de)
    exact ⟨_,(test d de db uu).mp h ▸ uu⟩
  rintro ⟨s,ss⟩
  obtain ⟨_,d,de⟩ := p.moves.dilations s (product_axes ss).1
  obtain ⟨_,db⟩ := d.total b
  exact ⟨_,_,_,d,de,db,(test d de db ss).mpr rfl⟩

theorem rf_axial (h : ev_input Q e o)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e) :
    rf_law Q e o ↔ ∀ a, Radial Q e a →
      ∃ D u v, Dilation Q D ∧ D e u ∧ D b v ∧ ev_link Q a b u v := by
  obtain ⟨f,st⟩ := ev_forward h
  have p := st.1.spine
  have ab : Abelian Q e f := ev_commute p h.2.2.2
  refine ⟨fun r a _ => (rf_any h (rf_forward r).2 cal).2 a b,?_⟩
  intro m
  have g := ev_from_squares p ab (fun a ra => (rf_square p ab cal ra).mp (m a ra))
  exact ⟨h.1,h.2.1,b,rf_any h g cal⟩

#print axioms rf_square
#print axioms rf_axial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
