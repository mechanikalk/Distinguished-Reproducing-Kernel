import EdgeEntry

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

namespace Common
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


/- The positive squared radius is itself a norm. When the cutoff
   value is zero, use a point of that norm in the second ball. -/
theorem spare_point (p : Spine Q e f o) (m : Mobile Q e f i)
    (rx : Radial Q e x) (pa : Positive Q e a) :
    ∃ z, Radial Q e z ∧ ¬ Origin Q z ∧ Ball Q e x z a := by
  rcases p.split rx with hx|nx
  · obtain ⟨z,nz⟩ := pos_rep m pa
    have rz := norm_input nz
    have sub := m.panel.moves.commute hx (m.panel.moves.plus_zero rz hx)
    refine ⟨z,rz,?_,ball_reverse m pa (ball_from m sub (bound_exact m nz))⟩
    intro hz
    obtain ⟨_,cj,mul⟩ := nz
    exact pos_nonzero m pa ((m.panel.moves.norm_zero m.panel.reflection m.panel.projection
      cj (m.panel.drawing_comm mul)).mpr hz)
  exact ⟨x,rx,nx,.inl rfl⟩

/- One printed sample suffices at the cutoff. The possible perturbation
   fits every earlier radius and keeps the offset fixed at the origin. -/
theorem finite_nonzero_fit (d : DualTests Q e f o) (s : Driven.Script Q e U)
    (mk : Mark Q e k) :
    ∃ z, Radial Q e z ∧ ¬ Origin Q z ∧
      ∀ j, Mark Q e j → Later Q e j k → MotionTest.Fits Q e U z j := by
  have p := d.1.geometry.spine
  have l := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  obtain ⟨⟨i,gi,pr⟩,fast,_⟩ := script_lift d s
  have t := (generator_iff m).mp gi
  have b : Basis.Basic (FlagPlane Q e f) (east p) (north p) i :=
    ⟨t.panel,t.panel.no_return m.bootstrap.clean,t.turn⟩
  have mark := lift_mark_iff l p (ae:=east p) rfl
  have axis := l.radial_iff (k:=east p) (.inl rfl)
  obtain ⟨h,rfl⟩ := l.onto k
  have mh := (mark h).mpr mk
  obtain ⟨x,hx⟩ := printed_samples b pr h mh
  have rx := map_sample_axis m fast mh hx
  obtain ⟨a,ra,pa⟩ := radius_exists m mh
  obtain ⟨z,rz,nz,near⟩ := spare_point (flag_spine p) m rx pa
  refine ⟨z.point,(axis z).mp rz,fun oz => nz ((l.origin z).mpr oz),?_⟩
  intro j mj jk u hu
  obtain ⟨j,rfl⟩ := l.onto j
  obtain ⟨v,rfl⟩ := l.onto u
  have mi := (mark j).mpr mj
  have ih := (lift_later_iff l p (ae:=east p) rfl j h).mpr jk
  obtain ⟨w,rw,_⟩ := radius_exists m mi
  have ru := (axis v).mp (map_sample_axis m fast mi (x:=v) hu)
  have left := radius_fast m fast mi rw mi mh (now m mi) ih (x:=v) hu hx
  have right := RealAxis.radius_shrink m mi mh ih rw ra near
  exact ⟨w.point,x.point,(lift_radius_iff l p (ae:=east p) rfl j w).mp rw,
    (lift_ball_iff l p (ae:=east p) rfl v x w ru).mp left,
    (lift_ball_iff l p (ae:=east p) rfl x z w ((axis x).mp rx)).mp right⟩

theorem centre_pass (r : ReturnsAt K e f o) (s : Driven.Script (Links K) e U)
    (mk : Mark (Links K) e k) :
    ∃ M N, Pass K e U o k M N ∧ M o o ∧ N o o := by
  have p := r.spine
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨z,rz,nz,fit⟩ := finite_nonzero_fit r.source.diagonal.tests s mk
  obtain ⟨M,N,g,me⟩ :=
    ((datum_axis_orbit r.datum).1 z ((p.aligned_axis z).mpr rz)).resolve_left
      (fun eq => nz (eq.symm ▸ p.origin))
  obtain ⟨a,ma⟩ := g.1.1 o
  obtain ⟨b,nb⟩ := g.2.1.1 o
  exact ⟨M,N,⟨g,z,z,me,(p.incidence.projective_plus p.moves _ _ _).mpr
    (ops.commute p.origin (ops.plus_zero rz p.origin)),fit⟩,
    p.pin ((g.zero ma).mp p.origin) ▸ ma,p.pin ((g.swap.zero nb).mp p.origin) ▸ nb⟩

theorem centre (r : ReturnsAt K e f o) (s : Driven.Script (Links K) e U) :
    Redo K e U o o e := by
  refine ⟨o,o,o,?_,?_,r.1.1 o⟩
  · intro k mk
    obtain ⟨M,N,g,h,_⟩ := centre_pass r s mk
    exact ⟨M,N,g,h⟩
  intro k mk
  obtain ⟨M,N,g,_,h⟩ := centre_pass r s mk
  exact ⟨M,N,g,h⟩

theorem finite_agreement (r : ReturnsAt K e f o) (s : Driven.Script (Links K) e U)
    (mk : Mark (Links K) e k) : Agree K (PrefixRedo K e U k) := by
  intro x y z
  constructor
  · intro hit
    obtain ⟨M,N,g,_,_⟩ := centre_pass r s mk
    obtain ⟨a,ma⟩ := g.1.1.1 x
    obtain ⟨b,nb⟩ := g.1.2.1.1 y
    exact ⟨o,M,N,a,b,g,ma,nb,(g.1.2.2 ma nb z).1.mp hit⟩
  rintro ⟨_,_,_,_,_,g,ma,nb,h⟩
  exact (g.1.2.2 ma nb z).1.mpr h

#print axioms spare_point
#print axioms finite_nonzero_fit
#print axioms centre_pass
#print axioms centre
#print axioms finite_agreement

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

