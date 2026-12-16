import DecisionObservation

/- A single contact test reads an infinite binary question. The unit and
   zero are recovered labels. Both measurements use the same pair. -/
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
open NativeIncidencePlane (Numeral)
open PencilMoves (drawn_axis product_axis)

theorem nonsample_contact (h : Three Q e f i) (sw : Sweep Q e) :
    ∃ x k U, Radial Q e x ∧ Radial Q e k ∧ Q k x ∧
      PointRapidTo Q e f i U x ∧ (∀ n, ¬ Q k (U n)) ∧
      (∀ C, ¬ PointEncoded Q e f i C x) := by
  obtain ⟨_,_,num,nx⟩ := third_norm h sw
  obtain ⟨x,U,live,out,apart⟩ := live_nonsample h num nx
  have rx := (rapid_separation h live live.2).1
  have base := Basis.basic_of_three h
  have nz : ¬ Origin Q x := fun z => out _ (Basis.Encoding.zero base z)
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨k,rk,xk⟩ := p.radial_hit r pr rx nz
  have kx := (h.symmetric x k).mp xk
  refine ⟨x,k,U,rx,rk,kx,live,?_,out⟩
  intro n hit
  obtain ⟨_,enc,_⟩ := live.1
  obtain ⟨t,_,draw⟩ := enc n
  exact apart n (polar_single h rk (drawn_axis r ⟨t,draw⟩) rx hit kx)

theorem zero_entry (g : RealizesKernel Q e f i K) (ho : Origin Q o) (x y : X) :
    K x y o ↔ Q x y := by
  constructor
  · exact fun v => (Profile.compact_zero g.1 ((g.2 _ _ _).mp v)).mp ho
  · intro hit
    obtain ⟨z,_,m,_⟩ := Profile.compact_value g.1 x y
    have eq := g.1.ground.2.moves.zero_unique ((Profile.compact_zero g.1 m).mpr hit) ho
    exact (g.2 _ _ _).mpr (eq ▸ m)

theorem polar_reading (r : ReturnsAt K e f o) (h : Three (Links K) e f i) :
    let P := Links K
    ∃ x k U, PointRapidTo P e f i U x ∧ (∀ n, ¬ K k (U n) o) ∧ K k x o ∧
      ∀ bits : Nat → Bool, ∃ y q t b,
        PointRapidTo P e f i (fun n => U (stopAt bits n)) y ∧
        Projective.metric P e true k y q t ∧
        ReadsBit K (∀ n, bits n = false) b ∧
        (AtUnit K b ↔ y=x) ∧ (AtUnit K b ↔ K k y o) ∧
        (AtUnit K b ↔ q=e) ∧ (AtUnit K b ↔ t=o) ∧
        (∀ z, ReadsBit K (∀ n, bits n = false) z → z=b) := by
  intro P
  have g := (realization_iff_three r).mpr h
  have s := r.source
  have ho := r.spine.origin
  have zero := zero_entry g ho
  have sw := r.spine.sweep
  have panel := panel_of_three h
  have clean := Direction.clean panel (sw.rays (normalized_unit panel))
  obtain ⟨x,k,U,rx,rk,kx,live,miss,_⟩ := nonsample_contact h sw
  have apart (n : Nat) (eq : U n=x) := miss n (eq.symm ▸ kx)
  refine ⟨x,k,U,live,fun n hit => miss n ((zero _ _).mp hit),(zero _ _).mpr kx,?_⟩
  intro bits
  obtain ⟨y,run,ry,decode,_⟩ := stopped_reading h live apart bits
  obtain ⟨q,t,metric⟩ := Flow.available panel clean k y
  obtain ⟨unit,origin⟩ := Flow.edge_value panel clean metric
  have edge : y=x ↔ P k y := ⟨fun eq => eq.symm ▸ kx,fun ky => polar_single h rk ry rx ky kx⟩
  obtain ⟨b,bit⟩ := (s.readable _).mpr (limit_wlpo h live apart bits)
  have mark := bit.2.symm.trans decode.symm
  have cell := mark.trans edge
  exact ⟨y,q,t,b,run,metric,bit,mark,cell.trans (zero k y).symm,cell.trans unit,
    (cell.trans origin).trans ⟨fun z => r.spine.pin z,fun eq => eq.symm ▸ ho⟩,
    fun _ bz => s.unique_bit bz bit⟩

#print axioms nonsample_contact
#print axioms zero_entry
#print axioms polar_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
