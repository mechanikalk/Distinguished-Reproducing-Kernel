import CommonEntry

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Repeat
open Common
open EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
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

variable {F : X → X → X}


/- Use one printed value at a sufficiently late mark for each individual
   test. This does not require a point stream or a rule choosing witnesses. -/
theorem samples_intersection (m : Mobile Q e f i) (samples : Readings.Samples Q e U)
    (fast : Flow.FastGraph Q e U) (h : End Q e U x) : Intersects Q e U x := by
  intro j mj y val
  obtain ⟨a,ra,pa⟩ := radius_exists m mj
  have after : Tail Q e (Later Q e j) := ⟨j,mj,fun _ _ g => g⟩
  obtain ⟨k,mk,jk,test⟩ := take_sample m (both_tails m after (at_end h pa))
  obtain ⟨v,sample⟩ := samples k mk
  exact ⟨a,v,ra,radius_fast m fast mj ra mj mk (now m mj) jk val sample,test v sample⟩

theorem script_offset (d : DualTests Q e f o) (m : Mobile Q e f i)
    (gi : Generator Q e j) (pr : Flow.Printed Q e j U) (fast : Flow.FastGraph Q e U)
    (hit : Intersects Q e U x) (s : Small Q e f v) (add : Plus Q e f x v y) :
    Intersects Q e U y := by
  have turn := (generator_iff m).mp gi
  have h := d.1.geometry
  have b : Basis.Basic Q e f j :=
    ⟨turn.panel,turn.panel.no_return (Polar.clean h.spine h.anchor),turn.turn⟩
  have samples := Readings.printed_samples b pr
  have finish := Common.script_end m samples fast hit
  apply samples_intersection m samples fast
  intro t ht
  obtain ⟨a,pa,near⟩ := close_chain m add.1 ht
  obtain ⟨k,mk,tail⟩ := finish a pa
  refine ⟨k,mk,fun r mr h u l => ?_⟩
  exact near (ball_reverse m pa (ball_from m add (s a pa)))
    (ball_reverse m pa (tail r mr h u l))

/- A displacement invisible at all positive resolutions moves a meeting
   point to another meeting point. The offset c stays fixed, so the
   same displacement is added to the unit image. -/
theorem translate_meeting (d : DualTests Q e f o) (run : Driven.Script Q e U)
    (hit : Intersects Q e U x) (add : Plus Q e f c x a)
    (v : Flag Q e f)
    (small : Small (FlagPlane Q e f) (east d.1.geometry.spine) (north d.1.geometry.spine) v)
    (step : Plus Q e f a v.point b) :
    ∃ w, Plus Q e f c w b ∧ Intersects Q e U w := by
  have p := d.1.geometry.spine
  have l := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  obtain ⟨⟨_,gj,pr⟩,fast,meet⟩ := Driven.script_lift d run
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
  have hw := script_offset (flag_tests d) m gj pr fast ((meet x').mpr hit) small sw
  obtain ⟨_,ops,ref,pr⟩ := m.panel.toPanel
  exact ⟨w.point,(plus c' w b').mp (ops.regroup ref pr m.panel.no_box h sw s),(meet w).mp hw⟩

/- A single chart and a single input e suffice. The chart need not
   return and there is no hypothesis on any other input. A small
   displacement would produce a second surviving unit image unless
   its translate were zero. Testing both signs rules out that escape. -/
theorem pinned_germ (r : ReturnsAt K e f o) (t : Driven.Script (Links K) e U)
    (live : Left K e U c e a) (pin : ∀ b, Left K e U c e b → b=a) :
    GermInvariant K e o := by
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have ops := Seed.moves p.incidence p.moves
  have l := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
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
    obtain ⟨w,sw,hw⟩ := translate_meeting d t meet add v small step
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

#print axioms samples_intersection
#print axioms script_offset
#print axioms translate_meeting
#print axioms pinned_germ

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
