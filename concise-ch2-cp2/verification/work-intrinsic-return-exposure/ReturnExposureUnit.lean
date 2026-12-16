import ReturnExposureRank
import ReturnExposureNatural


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

theorem ev_rows (a : SameRow Q x u) (b : SameRow Q y v) : ev_link Q x y u v :=
  fun _ h s => h.2.1 u y v (fun _ _ t _ => b t)
    (h.1 x y u (fun _ _ t _ => a t) s)

theorem ev_radial (p : Spine Q e f o) (ra : Radial Q e a) :
    ProjectiveScale Q e a e a :=
  (p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨ra,_,_,_,_,p.row_zero (.inl rfl),p.unit_right ra,p.times_zero_right ra,p.row_zero ra⟩

/-- No condition at any of the other readings is required. Carry a
    loop based at the recovered frame to the single calibrated pair. -/
theorem ev_commute (p : Spine Q e f o) (pin : ev_unit Q e) : Abelian Q e f := by
  obtain ⟨b,test⟩ := pin
  apply panel_abelian p
  rintro z ⟨x,y,u,v,gx,gy,gu,gv,path⟩
  have r := ev_trans (ev_rows (p.labels (p.row_zero (.inl rfl)) gx)
    (p.labels (p.incidence.mark p.origin) gy)) ((ev_path p).mpr path)
  have s := ev_trans r (ev_rows (p.labels gu (p.row_zero gu.1))
    (p.labels gv (p.incidence.mark p.origin)))
  have bf := ev_mark_map p e b
  exact test z gu.1 (ev_natural p (ev_pull_change p e b) s
    (ev_axis_map p (ev_radial p (.inl rfl)) b) bf (ev_axis_map p (ev_radial p gu.1) b) bf)

theorem ev_unit_iff (p : Spine Q e f o) : ev_unit Q e ↔ Abelian Q e f := by
  refine ⟨ev_commute p,fun c => ⟨f,?_⟩⟩
  intro z rz s
  exact (panel_pin_iff p).mpr c z
    ⟨_,_,_,_,p.row_zero (.inl rfl),p.incidence.mark p.origin,p.row_zero rz,
      p.incidence.mark p.origin,(ev_path p).mp s⟩

theorem ev_cover_of (p : Spine Q e f o) : ev_cover Q e := by
  intro x y
  obtain ⟨z,rz,v⟩ := strip_total p x y
  obtain ⟨_,_,_,b,gi,gj,gk,_,w⟩ := panel_right p (p.unit_right rz)
  exact ⟨b,ev_trans ((ev_path p).mpr v)
    (ev_trans (ev_rows (p.labels (p.row_zero rz) gi) (p.labels (p.incidence.mark p.origin) gj))
      (ev_trans ((ev_path p).mpr w)
        (ev_rows (p.labels gk (p.row_zero (.inl rfl))) (fun _ => Iff.rfl))))⟩

/-- The same probe relation controls dimension and scalar commutation. -/
def ev_input (Q : X → X → Prop) (e o : X) :=
  sc_base Q e o ∧ pj_axis Q e o ∧ ev_cover Q e ∧ ev_unit Q e

/-- Reconstruct directly. Only the converse needs the older axial
    construction via returning tables. -/
theorem ev_forward (h : ev_input Q e o) : ∃ f, Start Q e f o := by
  obtain ⟨g,ax,all,pin⟩ := h
  obtain ⟨i,p,anc⟩ := ev_plane g ax all pin
  obtain ⟨_,_,z,_,neg,hit⟩ := anc
  exact ⟨i,weak_sketch_iff.mpr p,(commute_abelian p).mpr (ev_commute p pin),
    (contact_iff p).mpr ⟨_,_,z,neg,hit⟩⟩

theorem ev_start : ev_input Q e o ↔ ∃ f, Start Q e f o := by
  refine ⟨ev_forward,?_⟩
  rintro ⟨_,st⟩
  have p := (sx_table st).spine
  obtain ⟨_,comm⟩ := (commute_presents p).mp (start_iff.mp st)
  exact ⟨sc_base_of st,pj_axis_of st,ev_cover_of p,(ev_unit_iff p).mpr
    ((commute_abelian p).mp comm)⟩

theorem ev_upper : ev_input Q e o ↔ pj_base Q e o ∧ pj_bound Q :=
  ev_start.trans pj_start.symm

#print axioms ev_rows
#print axioms ev_radial
#print axioms ev_commute
#print axioms ev_unit_iff
#print axioms ev_cover_of
#print axioms ev_input
#print axioms ev_forward
#print axioms ev_start
#print axioms ev_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
