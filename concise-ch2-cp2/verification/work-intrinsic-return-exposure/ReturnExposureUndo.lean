import ReturnExposureLaw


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

/-- After the change, rescale the first output to recover every
    original ordered-pair observation. At collapse use the origin. -/
def ev_undo (Q M : X → X → Prop) (e z : X) :=
  (Origin Q z ∧ ev_measure Q M e z) ∨
  ∃ D, Dilation Q D ∧ D e z ∧
    ∀ {x y u v t}, M x u → M y v → D u t → ev_link Q t v x y

def ev_partner (Q : X → X → Prop) (e x y z : X) :=
  ∃ r, Origin Q r ∧ ∃ w, IntrinsicSum Q x w r ∧ ev_undo Q (ev_relay Q w y) e z

theorem ev_undo_iff (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (value : ev_measure Q M e d) :
    ev_undo Q M e z ↔ NativeIncidencePlane.Reciprocal Q e f d z := by
  obtain ⟨i,mi⟩ := m.1 e
  obtain ⟨j,mj⟩ := m.1 f
  have ar := (ev_measure_iff p ab m mi mj).mp value
  have rd := ev_factor p ar
  constructor
  · rintro (⟨zero,v⟩|⟨_,dil,de,back⟩)
    · have eq := area_single p ar ((ev_measure_iff p ab m mi mj).mp v)
      exact .inl ⟨eq.symm ▸ zero,zero⟩
    obtain ⟨_,di⟩ := dil.total i
    obtain ⟨_,zd⟩ := p.product (dil.ray de) rd
    have sc := (ev_scale_iff p dil de).mp (show ev_apply Q _ i _ from
      ⟨_,di,fun _ => Iff.rfl⟩)
    have eq := (ev_area p ab (area_scale_first p ar sc (ev_scaled_axis p zd))
      (unit_area p)).mp (back mi mj di)
    exact .inr (eq ▸ ab zd)
  rintro (⟨od,oz⟩|dz)
  · have eq := (p.pin od).trans (p.pin oz).symm
    exact .inl ⟨oz,eq ▸ value⟩
  obtain ⟨D,dil,de⟩ := p.moves.dilations _ (product_axes dz).2
  refine .inr ⟨D,dil,de,?_⟩
  intro x y u v t mx my du
  obtain ⟨b,base⟩ := ev_total_area p ab x y
  obtain ⟨_,bd⟩ := p.product (ev_factor p base) rd
  have out := ev_area_map p ab m mi mj ar mx my base bd
  have sc := (ev_scale_iff p dil de).mp (show ev_apply Q D u t from
    ⟨_,du,fun _ => Iff.rfl⟩)
  have undo := ab (p.associate bd dz (p.unit_right (ev_factor p base)))
  exact (ev_area p ab (area_scale_first p out sc (ev_scaled_axis p undo)) base).mpr rfl

#print axioms ev_undo
#print axioms ev_partner
#print axioms ev_undo_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
