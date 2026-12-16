import MotionEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- A displacement invisible at all positive resolutions moves a meeting
   point to another meeting point. The offset c stays fixed, so the
   same displacement is added to the unit image. -/
theorem translate_meeting (d : DualTests Q e f o) (run : PairedRun Q e f U)
    (hit : Intersects Q e U x) (add : Plus Q e f c x a)
    (v : Flag Q e f)
    (small : Small (FlagPlane Q e f) (east d.1.geometry.spine) (north d.1.geometry.spine) v)
    (step : Plus Q e f a v.point b) :
    ∃ w, Plus Q e f c w b ∧ Intersects Q e U w := by
  have p := d.1.geometry.spine
  have l := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  obtain ⟨src,meet⟩ := run_lift d run
  obtain ⟨x',rfl⟩ := l.onto x
  obtain ⟨a',rfl⟩ := l.onto a
  obtain ⟨b',rfl⟩ := l.onto b
  obtain ⟨c',rfl⟩ := l.onto c
  have plus (i j k : Flag Q e f) := l.plus p (a:=east p) (b:=north p)
    (x:=i) (y:=j) (z:=k) rfl rfl
  have h := (plus c' x' a').mpr add
  have s := (plus a' v b').mpr step
  have rx := ((m.panel.plus_iff _ _ _).mpr h).2.1
  have rv := ((m.panel.plus_iff _ _ _).mpr s).2.1
  obtain ⟨w,sw⟩ := m.panel.moves.sum_exists (flag_spine p).origin rx rv
  have hw := sight_offset m src.2.1 src.2.2 ((meet x').mpr hit) small sw
  obtain ⟨_,ops,ref,pr⟩ := m.panel.toPanel
  exact ⟨w.point,(plus c' w b').mp (ops.regroup ref pr m.panel.no_box h sw s),(meet w).mp hw⟩

/- A single chart and a single input e suffice. The chart need not
   return and there is no hypothesis on any other input. A small
   displacement would produce a second surviving unit image unless
   its translate were zero. Testing both signs rules out that escape. -/
theorem pinned_germ (r : ReturnsAt K e f o) (t : MotionTest.Trace (Links K) e U)
    (live : Left K e U c e a) (pin : ∀ b, Left K e U c e b → b=a) :
    GermInvariant K e o := by
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have ops := Seed.moves p.incidence p.moves
  have l := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  have h := (axis_run d).mp ((trace_iff d).mp t)
  obtain ⟨_,z,plus,meet⟩ := survives_unit r live
  have add := (p.incidence.projective_plus p.moves _ _ _).mp plus
  have ra := add.1
  have test (v : Flag (Links K) e f)
      (small : Small (FlagPlane (Links K) e f) (east p) (north p) v) :
      Origin (Links K) v.point ∨ Plus (Links K) e f a v.point o := by
    obtain ⟨_,_,nv,_⟩ := small _ (pos_unit m)
    have rv := (l.radial_iff (k:=east p) (.inl rfl) v).mp (norm_input nv)
    obtain ⟨b,step⟩ := ops.sum_exists p.origin ra rv
    rcases p.split step.1 with zero|nz
    · exact .inr (p.pin zero ▸ step)
    obtain ⟨w,sw,hw⟩ := translate_meeting d h meet add v small step
    have shift := (p.incidence.projective_plus p.moves _ _ _).mpr sw
    obtain ⟨_,_,g,me⟩ := shift_pair r shift nz
    have eq := pin b ((keep_pair g me shift hw).1 _ _ me)
    have same := ops.cancel p.origin (eq ▸ step : Plus (Links K) e f a v.point a)
      (ops.plus_zero ra p.origin)
    exact .inl (same.symm ▸ p.origin)
  apply (germ_iff r).mpr
  apply (unit_alone_iff d).mpr
  intro v small
  apply (l.origin v).mpr
  rcases test v small with z|av
  · exact z
  obtain ⟨_,_,nv,_⟩ := small _ (pos_unit m)
  have zp := (flag_spine p).origin
  obtain ⟨u,neg⟩ := m.panel.moves.solve zp (norm_input nv) (zero_axis zp)
  have opp := (l.plus p (a:=east p) (b:=north p) rfl rfl).mp neg
  rcases test u (fun _ pr => bound_opp m (small _ pr) ⟨_,zp,neg⟩) with z|au
  · have rv := (l.radial_iff (k:=east p) (.inl rfl) v).mp (norm_input nv)
    have eq : v.point=o := ops.single p.origin (ops.plus_zero rv z) opp
    exact eq.symm ▸ p.origin
  have eq := ops.cancel p.origin av au
  exact p.double_zero ⟨_,p.origin,eq.symm ▸ opp⟩

theorem chart_germ (r : ReturnsAt K e f o) (t : MotionTest.Trace (Links K) e U)
    (g : MotionTest.Returns K e U c) : GermInvariant K e o := by
  obtain ⟨a,h⟩ := g.1.1 e
  exact pinned_germ r t h (fun _ v => pin_left r.spine g g r.spine.unit h h v h)

/- One returning chart forces regularity at every pair of offsets.
   Even one surviving unit assignment with a unique output suffices.
   Conversely, the offset of such a chart can be taken to be o or e. -/
theorem single_chart (r : ReturnsAt K e f o) (t : MotionTest.Trace (Links K) e U) :
    MotionTest.Regular K e U ↔ ∃ c, MotionTest.Returns K e U c := by
  constructor
  · intro reg
    have p := r.spine
    rcases reg e o (.inl rfl) (zero_axis p.origin)
        (fun h => p.unit (h.symm ▸ p.origin)) with ret|ret
    · exact ⟨_,ret⟩
    exact ⟨_,ret⟩
  rintro ⟨_,g⟩
  have d := r.source.diagonal.tests
  have run := (trace_iff d).mp t
  have sep := (germ_iff r).mp (chart_germ r t g)
  obtain ⟨_,h⟩ := g.1.1 e
  obtain ⟨z,_,hit⟩ := (survives_unit r h).2
  exact (MotionTest.regular_iff r run).mpr ⟨z,hit,fun _ k =>
    Escape.at_most_one d sep ((axis_run d).mp run) k hit⟩

theorem single_value (r : ReturnsAt K e f o) (t : MotionTest.Trace (Links K) e U) :
    MotionTest.Regular K e U ↔
      ∃ c a, Left K e U c e a ∧ ∀ b, Left K e U c e b → b=a := by
  apply (single_chart r t).trans
  constructor
  · rintro ⟨c,g⟩
    obtain ⟨a,h⟩ := g.1.1 e
    exact ⟨c,a,h,fun _ v => pin_left r.spine g g r.spine.unit h h v h⟩
  rintro ⟨c,a,h,u⟩
  have d := r.source.diagonal.tests
  have run := (axis_run d).mp ((trace_iff d).mp t)
  have sep := (germ_iff r).mp (pinned_germ r t h u)
  exact ⟨c,extend_contact r (fun _ _ => Escape.at_most_one d sep run) h⟩

theorem chart_range (r : ReturnsAt K e f o) :
    MotionTest.Reproduces K e o ↔ RangeLaw K e o ∧
      ∀ U, MotionTest.Trace (Links K) e U → ∃ c, MotionTest.Returns K e U c := by
  constructor
  · exact fun s => ⟨(full_range r s).1,fun U t => (single_chart r t).mp (s.1 U t)⟩
  rintro ⟨law,h⟩
  obtain ⟨U,t,_⟩ := unit_trace r ((centre_range r).mp law).1
  have reg := fun V v => (single_chart r v).mpr (h V v)
  exact ⟨reg,U,t,(rebase_iff r t (reg U t)).mpr law⟩

theorem value_range (r : ReturnsAt K e f o) :
    MotionTest.Reproduces K e o ↔ RangeLaw K e o ∧
      ∀ U, MotionTest.Trace (Links K) e U →
        ∃ c a, Left K e U c e a ∧ ∀ b, Left K e U c e b → b=a := by
  apply (chart_range r).trans
  exact and_congr Iff.rfl (forall_congr' (fun _ => forall_congr' (fun t =>
    (single_chart r t).symm.trans (single_value r t))))

/- Uniqueness is required just once, on the rebasing trace. All other
   traces need only a surviving assignment, at any offset. -/
theorem one_pin (r : ReturnsAt K e f o) :
    MotionTest.Reproduces K e o ↔
      (∀ V, MotionTest.Trace (Links K) e V → ∃ b y, Left K e V b e y) ∧
      ∃ U c a, MotionTest.Trace (Links K) e U ∧ Rebase K e o U ∧
        Left K e U c e a ∧ ∀ b, Left K e U c e b → b=a := by
  constructor
  · intro s
    obtain ⟨U,t,base⟩ := s.2
    have every := ((value_range r).mp s).2
    obtain ⟨c,a,h,pin⟩ := every U t
    refine ⟨?_,U,c,a,t,base,h,pin⟩
    intro V v
    obtain ⟨b,y,h,_⟩ := every V v
    exact ⟨b,y,h⟩
  rintro ⟨every,U,c,a,t,base,h,pin⟩
  have d := r.source.diagonal.tests
  have sep := (germ_iff r).mp (pinned_germ r t h pin)
  refine ⟨?_,U,t,base⟩
  intro V v
  have run := (axis_run d).mp ((trace_iff d).mp v)
  obtain ⟨b,_,l⟩ := every V v
  exact (single_chart r v).mpr ⟨b,
    extend_contact r (fun _ _ => Escape.at_most_one d sep run) l⟩

#print axioms translate_meeting
#print axioms pinned_germ
#print axioms chart_germ
#print axioms single_chart
#print axioms single_value
#print axioms chart_range
#print axioms value_range
#print axioms one_pin
end RankTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
