import NativeCodeIteration
import NativeCodePath

/-! The geometric and code comparisons that are read at every stage.
Each stream assembly and each metric hypothesis is visible here. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y}

structure FiniteAgreement (h : Three Q e f i) (k : Three R a b c) : Prop where
  codes : ∀ z w, cadd h z w=cadd k z w ∧ cmul h z w=cmul k z w ∧
    cstar h z=cstar k z ∧ cinv h z=cinv k z ∧ sample_codes h z w=sample_codes k z w
  points : ∀ x, DrawnPoint Q e f i x → ∃ p, CommonPoint Q e f i R a b c x p
  unique : ∀ x p q, CommonPoint Q e f i R a b c x p → CommonPoint Q e f i R a b c x q →
    SameRow R p q
  matching : ∀ x y p q, CommonPoint Q e f i R a b c x p → CommonPoint Q e f i R a b c y q →
    (Q x y ↔ R p q) ∧ (∃ u v r s, Metric Q e f true x y u v ∧ Metric R a b true p q r s ∧
      Common Q e f i R a b c u r ∧ Common Q e f i R a b c v s) ∧
    ∀ sign u r, Common Q e f i R a b c u r →
      (Quadrance Q e f sign x y u ↔ Quadrance R a b sign p q r) ∧
      (Spread Q e f sign x y u ↔ Spread R a b sign p q r)
  speed : ∀ (U : Nat → X) (V : Nat → Y), (∀ n, Common Q e f i R a b c (U n) (V n)) →
    (PointRapid Q e f i U ↔ PointRapid R a b c V)
  outputs : ∀ C D : Nat → GaussianCode, QuickSamples Q e f (fun n => sample_codes h (C n) (D n)) ↔
    QuickSamples R a b (fun n => sample_codes k (C n) (D n))
  limits : Uniform Q e f i → ∀ V, PointRapid R a b c V →
    ∃ U x, PointRapidTo Q e f i U x ∧ ∀ n, Common Q e f i R a b c (U n) (V n)

theorem finite_agreement (h : Three Q e f i) (k : Three R a b c) : FiniteAgreement h k :=
  ⟨fun z w => ⟨cadd_agree h k z w,cmul_agree h k z w,cstar_agree h k z,cinv_agree h k z,
    sample_codes_agree h k z w⟩,fun _ => CommonPoint.total h k,
    fun _ _ _ g => g.unique h k,fun _ _ _ _ g l => ⟨g.incident h k l,g.compact h k l,
      fun s _ _ t => ⟨g.quadrance h k l t s,g.spread h k l t s⟩⟩,
    fun _ _ => rapid_iff h k,quick_samples_iff h k,fun u _ => common_limit h k u⟩

structure Report (Q : X → X → Prop) (e f i : X) : Prop where
  prior : Results Q e f i
  recovered : Recovered Q e f i
  kernel : ∀ n, let P := Again Q e f (List.replicate n true)
                Readback Q P e f ∧ Recovered P e f i
  alternate : (∀ steps, Readback Q (Again Q e f steps) e f ∧ Recovered (Again Q e f steps) e f i)
    ↔ ¬ Obstruction Q e f i
  measured : Readback Q (MeasuredEdges (Readings Q e f)) e f ↔ AllDiagonals (Readings Q e f)
  renamed : ∀ (V : Type) (name : X → V), (∀ x y, name x=name y → x=y) →
    let M := Labelled (Readings Q e f) name
    AllDiagonals M → Readback Q (MeasuredEdges M) e f ∧ Readback Q (ByQuadrance M) e f
  separation : Faithful Q e f ↔ StableEquality X
  metric : MetricLaws Q e f ↔ AllDiagonals (Readings Q e f) ∧ Faithful Q e f
  coordinate : ¬ PairInvariant Q e f (Turn Q e f)
  phases : ∃ j, Opposite Q e f i j ∧ i≠j ∧
      SelectedMotion Q e f (PhaseTurn Q e f i) ∧ SelectedMotion Q e f (PhaseTurn Q e f j) ∧
      (¬ PhaseTurn Q e f j e i) ∧
      (∀ x y, PhaseTurn Q e f j x y ↔ PhaseTurn Q e f i y x) ∧
      ∀ S, SelectedMotion Q e f S ↔ PresentsPhase Q e f i S ∨ PresentsPhase Q e f j S
  reversal : ∃ r : Relabel Q Q, r.send e=e ∧ r.send f=f ∧
      ∀ S, SelectedMotion Q e f S → ∀ x y, S (r.send x) (r.send y) ↔ S y x
  direction : ∀ S, SelectedMotion Q e f S → ¬ RespectsIncidence Q e f S
  select : ∀ S, SelectedMotion Q e f S → ∃ j, Three Q e f j ∧ S e j ∧
      PresentsPhase Q e f j S ∧ ∀ x, S e x → x=j
  code : ∀ h : Three Q e f i, Uniform Q e f i → ∀ u v, RapidPath Q e f i u v ↔ PathCodes h u v
  finite : ∀ (Y : Type) (R : Y → Y → Prop) a b c (k : Three R a b c),
    FiniteAgreement recovered.inputs k

theorem report (h : Three Q e f i) : Report Q e f i :=
  ⟨results h,recover h,kernel_steps h,all_returns h,measure_readback h,
    fun _ => opaque_readback h,faithful_iff h,measured_metric h,turn_not_invariant h,
    two_phases h,reversal h,fun _ => loses_direction h,fun _ g => g.read h,
    fun k uni _ _ => rapid_path_iff_codes k uni,fun _ _ _ _ _ => finite_agreement h⟩

#print axioms finite_agreement
#print axioms report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
