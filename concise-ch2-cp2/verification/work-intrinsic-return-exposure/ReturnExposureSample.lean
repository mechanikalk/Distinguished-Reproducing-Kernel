import ReturnExposureSite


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

/-- On one ordered pair it suffices to find some common rescaling
    reproducing its observation. The scale can depend on the pair. -/
def ev_fit (Q M : X → X → Prop) (x y : X) :=
  ∃ u v D r t, M x u ∧ M y v ∧ Dilation Q D ∧ D x r ∧ D y t ∧ ev_link Q u v r t

def ev_local (Q : X → X → Prop) :=
  ∀ M, ev_pull Q M → ∀ x y, ev_fit Q M x y

theorem ev_local_of (h : ev_shared Q) : ev_local Q := by
  intro M m x y
  obtain ⟨_,d,t⟩ := h M m
  obtain ⟨_,dx⟩ := d.total x
  obtain ⟨_,dy⟩ := d.total y
  obtain ⟨_,mx⟩ := m.1 x
  obtain ⟨_,my⟩ := m.1 y
  exact ⟨_,_,_,_,_,mx,my,d,dx,dy,t mx my dx dy⟩

theorem ev_local_focus (h : ev_local Q) : ev_focus Q := by
  intro M m x y a b xa yb
  obtain ⟨_,_,_,_,_,mx,my,d,da,db,v⟩ := h _ (ev_inverse_pull m) a b
  have back := ev_inverse_pull m
  exact ⟨_,_,d.ray da,ev_trans (ev_rows (ev_pull_row back xa mx)
    (ev_pull_row back yb my)) v⟩

theorem ev_live_area (p : Spine Q e f o) (ab : Abelian Q e f)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e)
    (base : Area Q e f e b t) : ¬ Origin Q t := by
  intro z
  obtain rfl := p.pin z
  have first := ev_radial p (zero_axis p.origin)
  have ar := area_scale_first p base first (ev_scaled_axis p (p.times_zero_left (zero_axis p.origin)))
  have eq := cal _ (zero_axis p.origin) ((ev_area p ab base ar).mpr rfl)
  exact p.unit (eq ▸ p.origin)

/-- A match on one calibrated pair already supplies a square root
    of the effect on all pairs. -/
theorem ev_sample (p : Spine Q e f o) (ab : Abelian Q e f)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e)
    (m : ev_pull Q M) (h : ev_measure Q M e z) (fit : ev_fit Q M e b) :
    ∃ a, Times Q e f a a z := by
  obtain ⟨i,v,_,a,j,mi,mv,d,de,db,vv⟩ := fit
  obtain ⟨_,mf⟩ := m.1 f
  obtain ⟨t,base⟩ := ev_total_area p ab e b
  have rt := ev_factor p base
  have ra := d.ray de
  have measure := (ev_measure_iff p ab m mi mf).mp h
  obtain ⟨_,tz⟩ := p.product rt (ev_factor p measure)
  have first := ev_area_map p ab m mi mf measure mi mv base tz
  obtain ⟨_,aa⟩ := p.product ra ra
  obtain ⟨_,at'⟩ := p.product ra rt
  obtain ⟨_,a_at⟩ := p.product ra (product_axis at')
  have left := area_scale_first p base (ev_radial p ra) (ev_scaled_axis p at')
  have sc := (ev_scale_iff p d de).mp (show ev_apply Q _ b j from ⟨_,db,fun _ => Iff.rfl⟩)
  have second := area_scale_second p ab left sc (ev_scaled_axis p a_at)
  have eq := (ev_area p ab first second).mp vv
  have same := p.cancel_right (ev_live_area p ab cal base)
    (p.associate aa at' a_at) (eq ▸ ab tz)
  exact ⟨_,same ▸ aa⟩

#print axioms ev_fit
#print axioms ev_local
#print axioms ev_local_of
#print axioms ev_local_focus
#print axioms ev_live_area
#print axioms ev_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
