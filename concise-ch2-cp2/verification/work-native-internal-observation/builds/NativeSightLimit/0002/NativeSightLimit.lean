import NativePencilBook

/-! A single source with a unique intersection rules out infinitesimal offsets. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open Flow (Positive Ball End Later)
open NativeIncidencePlane (Origin Radial Plus)
variable {X : Type} {Q U : X → X → Prop} {e f o d i x y : X}

def UniqueIntersection (Q : X → X → Prop) (e : X) (U : X → X → Prop) :=
  ∃ x, Intersects Q e U x ∧ ∀ y, Intersects Q e U y → y=x

def OneSource (Q : X → X → Prop) (e : X) :=
  ∃ U, Source Q e U ∧ UniqueIntersection Q e U

theorem sight_offset (m : Mobile Q e f i) (fast : Flow.FastGraph Q e U)
    (live : Basis.Live Q e U) (v : Intersects Q e U x)
    (s : Small Q e f d) (add : Plus Q e f x d y) : Intersects Q e U y := by
  have finish := (intersection_iff m fast live).mp v
  apply (intersection_iff m fast live).mpr
  intro t ht
  obtain ⟨a,pa,near⟩ := close_chain m add.1 ht
  obtain ⟨j,mj,tail⟩ := finish a pa
  refine ⟨j,mj,fun r mr h u l => ?_⟩
  exact near (ball_reverse m pa (ball_from m add (s a pa)))
    (ball_reverse m pa (tail r mr h u l))

theorem sight_separated (m : Mobile Q e f i) (fast : Flow.FastGraph Q e U)
    (live : Basis.Live Q e U) (one : UniqueIntersection Q e U) :
    Continuity.Separated Q e f := by
  obtain ⟨x,v,unique⟩ := one
  have rx := map_end_axis m live fast ((intersection_iff m fast live).mp v)
  obtain ⟨o,ho⟩ := m.tests.origin
  intro d small
  obtain ⟨_,_,nd,_⟩ := small _ (pos_unit m)
  obtain ⟨y,add⟩ := m.panel.moves.sum_exists ho rx (norm_input nd)
  have eq := unique y (sight_offset m fast live v small add)
  have zero := m.panel.moves.cancel ho (eq ▸ add : Plus Q e f x d x) (m.panel.moves.plus_zero rx ho)
  exact zero.symm ▸ ho

theorem sight_fixed_source (m : Mobile Q e f i) (src : Source Q e U) :
    Continuity.Settled Q e ↔ Continuity.Filled Q e ∧ UniqueIntersection Q e U := by
  refine ⟨fun s => ⟨settled_filled m s,settled_point m s src⟩,?_⟩
  rintro ⟨full,one⟩
  have sep := sight_separated m src.2.1 src.2.2 one
  obtain ⟨j,gj,_⟩ := src.1
  exact filled_settled m full (stable_at m ((generator_iff m).mp gj) sep).incidence

theorem sight_settled (m : Mobile Q e f i) (cov : Continuity.Cover Q e) :
    Continuity.Settled Q e ↔ Continuity.Filled Q e ∧ OneSource Q e := by
  refine ⟨fun s => ?_,fun ⟨full,_,src,one⟩ => (sight_fixed_source m src).mpr ⟨full,one⟩⟩
  obtain ⟨_,gj⟩ := cover_generator m cov
  have src := still_source m gj
  exact ⟨settled_filled m s,_,src,settled_point m s src⟩

theorem twin_mobile (g : DualTests Q e f o) (r : TwinRepresentative Q e f) :
    Mobile Q e f o := by
  have h := g.1.geometry
  have c : Abelian Q e f := (dilation_abelian h.spine h.anchor).mp g.2
  have contact := (contact_representative h.spine h.anchor c).mpr r
  exact (planar_iff.mp (h.spine.contact_plane h.anchor contact)).mobile h.spine.origin

theorem sight_limit (g : DualTests Q e f o) (cov : Continuity.Cover Q e)
    (r : TwinRepresentative Q e f) :
    Continuity.Settled Q e ↔ Continuity.Filled Q e ∧ OneSource Q e :=
  sight_settled (twin_mobile g r) cov

#print axioms UniqueIntersection
#print axioms OneSource
#print axioms sight_offset
#print axioms sight_separated
#print axioms sight_fixed_source
#print axioms sight_settled
#print axioms twin_mobile
#print axioms sight_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
