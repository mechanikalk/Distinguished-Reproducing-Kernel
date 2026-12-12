import NativeReplayPointGround

/-! No report, signed area graph, dimension, scalar operations or
given frame in this definition of a run. At the initial time the
unknown marks are tested, with the secant observations checked at
the appropriate two times. All later frames are recovered. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeRelationSelection (orthogonal)
open NativeIncidenceClaims (fullBits)
variable {X I : Type} {Q R : X → X → Prop} {s t a g : Bool}
  {p q : Nat → PointState X I} {k j : X → X → X} {cells : I → X → X}

def ChordStep (Q : X → X → Prop) (s : Bool) (u : PointState X I)
    (k : X → X → X) (v : PointState X I) :=
  SecantReadout Q u.e u.f s k ∧ Turn Q u.e u.f u.e v.e ∧ Turn Q u.e u.f u.f v.f ∧
  ∀ i x y, Turn Q u.e u.f x y → Turn Q u.e u.f (u.cell i x) (v.cell i y)

def PointRun (k j : X → X → X) (cells : I → X → X) (Q : X → X → Prop)
    (s t : Bool) (p : Nat → PointState X I) :=
  (∃ i, PointGround Q (p 0).e (p 0).f i) ∧ (∀ a x, (p 0).cell a x=cells a x) ∧
  ChordStep Q s (p 0) k (p 1) ∧ ChordStep Q t (p 1) j (p 2) ∧
  ∀ n, ∃ b w, ChordStep Q b (p n) w (p (n+1))

theorem step_chord (l : Relabel (@orthogonal 2) Q) {u v : PointState X I} :
    Step Q s u k v ↔ Frame Q u.e u.f ∧ ChordStep Q s u k v := by
  exact ⟨fun h => ⟨h.1,(secant_readout_iff l h.1 s k).mpr h.2.1,h.2.2⟩,
    fun h => ⟨h.1,(secant_readout_iff l h.1 s k).mp h.2.1,h.2.2⟩⟩

theorem PointRun.runs (h : PointRun k j cells Q s t p) : Runs k j cells Q fullBits s t p := by
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨C,he,hf,_⟩ := hi.ground.chart
  have l := asRelabel C
  have ready : ∀ n, Frame Q (p n).e (p n).f := by
    intro n
    induction n with
    | zero => rw [← he,← hf]; exact chart_frame C
    | succ n ih =>
      obtain ⟨_,_,_,ha,hg,_⟩ := h.2.2.2.2 n
      exact moved_frame l ih ha hg
  refine ⟨(realization l).mpr ⟨rfl,fun _ => rfl⟩,⟨i,(point_calibration.mp hi).2⟩,h.2.1,
    (step_chord l).mpr ⟨ready 0,h.2.2.1⟩,(step_chord l).mpr ⟨ready 1,h.2.2.2.1⟩,?_⟩
  intro n
  obtain ⟨b,w,hw⟩ := h.2.2.2.2 n
  exact ⟨b,w,(step_chord l).mpr ⟨ready n,hw⟩⟩

theorem Runs.points {b : Nat → Bool} (h : Runs k j cells Q b s t p) :
    PointRun k j cells Q s t p := by
  obtain ⟨l⟩ := (compatible_iff _).mp h.compatible
  obtain ⟨i,hi⟩ := h.2.1
  have hb := (l.plane.mp ((plane_iff _).mpr rfl)).2
  refine ⟨⟨i,point_calibration.mpr ⟨hb,hi⟩⟩,h.2.2.1,((step_chord l).mp h.2.2.2.1).2,
    ((step_chord l).mp h.2.2.2.2.1).2,?_⟩
  intro n
  obtain ⟨g,w,hw⟩ := h.2.2.2.2.2 n
  exact ⟨g,w,((step_chord l).mp hw).2⟩

theorem PointRun.unique (h : PointRun k j cells Q s t p) (u : PointRun k j cells R a g q) :
    Q=R ∧ s=a ∧ t=g ∧ p=q :=
  let v := h.runs.unique u.runs
  ⟨v.1,v.2.2⟩

theorem PointRun.observed (h : PointRun k j cells Q s t p) :
    PointPair k j ∧ Incidence k=Q ∧ Incidence j=Q ∧
      (Negative k ↔ s=false) ∧ (Negative j ↔ t=false) :=
  let v := h.runs.observed
  ⟨(point_pair_iff _ _).mpr v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1⟩

theorem PointRun.later (h : PointRun k j cells Q s t p) (n : Nat) (b c : Bool) :
    ∃ u v, PointRun u v (p n).cell Q b c (fun m => p (n+m)) ∧
      PointPair u v ∧ Incidence u=Q ∧ Incidence v=Q := by
  obtain ⟨u,v,r,hr,hu,hv⟩ := h.runs.later n b c
  exact ⟨u,v,r.points,(point_pair_iff _ _).mpr hr,hu,hv⟩

#print axioms ChordStep
#print axioms PointRun
#print axioms PointRun.runs
#print axioms PointRun.unique
#print axioms PointRun.later
end Concise.NativeIncidenceDiagram
