import ReturnExposureEffect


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

/-- Compare the action with two independent changes of scale.
    For fixed D and T it suffices to test the reference pair. -/
theorem ev_effect_iff (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (mi : M e i) (mj : M f j) (dil : Dilation Q D) (de : D e a)
    (line : Dilation Q N) (ne : N e b) (prod : Times Q e f b a c) :
    ev_effect Q M D N ↔ Area Q e f i j c := by
  have eval {x y u v z w} (dx : D x u) (ny : N y v)
      (base : Area Q e f x y z) (val : Times Q e f z c w) : Area Q e f u v w := by
    have sc := (ev_scale_iff p dil de).mp (show ev_apply Q D x u from
      ⟨_,dx,fun _ => Iff.rfl⟩)
    have sd := (ev_scale_iff p line ne).mp (show ev_apply Q N y v from
      ⟨_,ny,fun _ => Iff.rfl⟩)
    obtain ⟨_,az⟩ := p.product sc.1 (ev_factor p base)
    obtain ⟨_,last⟩ := p.product sd.1 (product_axis az)
    have eq := p.incidence.rays.single (p.associate prod az last) (ab val)
    exact eq ▸ area_scale_second p ab (area_scale_first p base sc (ev_scaled_axis p az))
      sd (ev_scaled_axis p last)
  constructor
  · intro h
    obtain ⟨_,nf⟩ := line.total f
    have ar := eval de nf (unit_area p) (p.unit_left (product_axis prod))
    exact ((ev_path p).mp (ev_reverse (h mi mj de nf))).area p ab ar
  intro ar x y u v r s mx my dx ny
  obtain ⟨_,base⟩ := ev_total_area p ab x y
  obtain ⟨_,val⟩ := p.product (ev_factor p base) (product_axis prod)
  exact (ev_area p ab (ev_area_map p ab m mi mj ar mx my base val)
    (eval dx ny base val)).mpr rfl

theorem ev_measure_iff (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (mi : M e i) (mj : M f j) : ev_measure Q M e z ↔ Area Q e f i j z := by
  constructor
  · rintro ⟨_,d,de,h⟩
    exact (ev_effect_iff p ab m mi mj d de (identity_dilation Q) rfl
      (p.unit_left (d.ray de))).mp h
  intro ar
  obtain ⟨_,d,de⟩ := p.moves.dilations _ (ev_factor p ar)
  exact ⟨_,d,de,(ev_effect_iff p ab m mi mj d de (identity_dilation Q) rfl
    (p.unit_left (ev_factor p ar))).mpr ar⟩

theorem ev_uniform (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M) :
    AxisValue Q e (ev_measure Q M e) := by
  obtain ⟨i,mi⟩ := m.1 e
  obtain ⟨j,mj⟩ := m.1 f
  obtain ⟨a,ar⟩ := ev_total_area p ab i j
  exact ⟨a,ev_factor p ar,(ev_measure_iff p ab m mi mj).mpr ar,
    fun _ h => area_single p ((ev_measure_iff p ab m mi mj).mp h) ar⟩

/-- Uniformity across the two slots exchanges the rank-one reading
    for the square of the common reading. -/
theorem ev_both (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (dil : Dilation Q D) (de : D e a) (aa : Times Q e f a a z) :
    ev_effect Q M D D ↔ ev_measure Q M e z := by
  obtain ⟨i,mi⟩ := m.1 e
  obtain ⟨j,mj⟩ := m.1 f
  exact (ev_effect_iff p ab m mi mj dil de dil de aa).trans (ev_measure_iff p ab m mi mj).symm

#print axioms ev_effect_iff
#print axioms ev_measure_iff
#print axioms ev_uniform
#print axioms ev_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
