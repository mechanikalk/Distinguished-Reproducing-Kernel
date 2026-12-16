import ReturnMidObservable
import ReturnMidTransport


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

variable {R S T U V : X → X → Prop}


/-- The positive and negative unit give two inequivalent graphs on
    every returning chart, prior to any further growth condition. -/
theorem mi_plus (du : Partners K L e f o) :
    mi_antipodal (ProbeHit (Links K) Eq) ∧ ¬ ∃ x, ProbeHit (Links K) Eq x x := by
  have r := datum_returns_at du.1
  have m := mi_id (Links K)
  have pole := (mi_hyperbolic du (mi_lift r m) (show e=e from rfl)).mpr (unit_square r.spine)
  exact ⟨(mi_anti du m).mpr pole,fun l => mi_exclusive du m ⟨(mi_loop r).mp l,pole⟩⟩

theorem mi_minus (du : Partners K L e f o) :
    ∃ S s, sc_pair (Links K) S (Reverse S) ∧ S e s ∧ Plus (Links K) e f e s o ∧
      (∃ x, ProbeHit (Links K) S x x) ∧ ¬ mi_antipodal (ProbeHit (Links K) S) ∧
      ¬ mi_same (Links K) Eq S := by
  have r := datum_returns_at du.1
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨s,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) (zero_axis p.origin)
  have fs := (antipode_data p neg).1
  have hit := (anchor_edge p.incidence p.moves anc fs.1).mpr ⟨_,p.origin,neg⟩
  obtain ⟨⟨S,T,h,es⟩,_⟩ := (rl_one_hit (rl_once_of r) fs.1).resolve_left
    (fun g => p.origin e (g ▸ links_swap hit))
  have m := mi_lift r (sc_basic h)
  have u := mi_self r m ((mi_fixed r m es).mpr fs)
  have loop : ∃ x, ProbeHit (Links K) S x x := ⟨e,s,es,hit⟩
  refine ⟨S,s,u,es,neg,loop,fun a =>
    mi_exclusive du u ⟨(mi_loop r).mp loop,(mi_anti du u).mp a⟩,?_⟩
  rintro ⟨_,g⟩
  exact (mi_plus du).2 (mi_diagonal_map g.flip loop)

theorem mi_to_plus (du : Partners K L e f o) (m : sc_pair (Links K) M (Reverse M))
    (hit : mi_antipodal (ProbeHit (Links K) M)) : mi_same (Links K) M Eq := by
  have r := datum_returns_at du.1
  obtain ⟨a,ea⟩ := m.1.1 e
  have l := mi_lift r m
  have norm := (mi_hyperbolic du l ea).mp ((mi_anti du m).mp hit)
  obtain ⟨U,_,_,g,_⟩ := mi_transport du l (mi_lift r (mi_id _)) ea
    (show e=e from rfl) norm (r.spine.unit_left (norm_square_fixed r.spine norm).1)
  exact ⟨U,g⟩

theorem mi_to_minus (du : Partners K L e f o) (m : sc_pair (Links K) M (Reverse M))
    (s : sc_pair (Links K) S (Reverse S)) (es : S e b)
    (neg : Plus (Links K) e f e b o)
    (hit : ∃ x, ProbeHit (Links K) M x x) : mi_same (Links K) M S := by
  have r := datum_returns_at du.1
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨a,ea⟩ := m.1.1 e
  have l := mi_lift r m
  obtain ⟨k,opp,norm⟩ := (mi_compact r l ea).mp ((mi_loop r).mp hit)
  have op := Seed.moves p.incidence p.moves
  have rk := (norm_square_fixed p norm).1
  obtain ⟨z,kb⟩ := p.product rk (antipode_data p neg).1.1
  have kz := p.left_dist neg (p.unit_right rk) kb (p.times_zero_right rk)
  have eq := op.cancel p.origin kz (op.commute p.origin opp)
  subst z
  obtain ⟨U,_,_,g,_⟩ := mi_transport du l (mi_lift r s) ea es norm (ab kb)
  exact ⟨U,g⟩

#print axioms mi_plus
#print axioms mi_minus
#print axioms mi_to_plus
#print axioms mi_to_minus
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
