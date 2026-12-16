import NativeReplayPointRun

/-! The self-return equivalence at the level of point operations alone.
Its quantitative tests compare drawings on the recovered integer axis. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
variable {X I : Type} {Q : X → X → Prop} {e f : X} {k j : X → X → X}
  {s t : Bool} {p : Nat → PointState X I} {cells : I → X → X}

def PointFoundations (Q : X → X → Prop) (e f : X) :=
  PointLaws Q e f ∧ ArithmeticLaws Q e f ∧ MetricLaws Q e f ∧
    ∃ i j, i≠j ∧ ∀ a, PointGround Q e f a ↔ a=i ∨ a=j

def PointCycle (Q : X → X → Prop) (p : Nat → PointState X I) (n : Nat) :=
  PointFoundations Q (p n).e (p n).f ∧
  p (n+4)=p n ∧ p (n+1)≠p n ∧ p (n+2)≠p n ∧ p (n+3)≠p n ∧
  ∀ a g, ∃ u v, PointRun u v (p n).cell Q a g (fun m => p (n+m)) ∧
    PointPair u v ∧ Incidence u=Q ∧ Incidence v=Q

theorem Foundations.points (h : Foundations Q e f) (hb : ¬ Box Q) : PointFoundations Q e f := by
  obtain ⟨a,b,c,i,j,hn,ht⟩ := h
  exact ⟨a,b,c,i,j,hn,fun z =>
    point_calibration.trans ⟨fun t => (ht z).mp t.2,fun t => ⟨hb,(ht z).mpr t⟩⟩⟩

theorem PointRun.cycle (h : PointRun k j cells Q s t p) (n : Nat) :
    PointCycle Q p n := by
  obtain ⟨l⟩ := (compatible_iff _).mp h.runs.compatible
  have hb := (l.plane.mp ((plane_iff _).mpr rfl)).2
  obtain ⟨_,_,hs⟩ := h.runs.2.2.2.2.2 n
  obtain ⟨he,h₁,h₂,h₃⟩ := h.runs.period n
  exact ⟨(foundations l hs.1).points hb,he,h₁,h₂,h₃,h.later n⟩

theorem point_solution (k j : X → X → X) (cells : I → X → X) :
    PointPair k j ↔
    ∃ s t p, PointRun k j cells (Incidence k) s t p ∧
      (∀ Q a g q, PointRun k j cells Q a g q → Q=Incidence k ∧ a=s ∧ g=t ∧ q=p) ∧
      (Negative k ↔ s=false) ∧ (Negative j ↔ t=false) ∧
      ∀ n, PointCycle (Incidence k) p n := by
  constructor
  · intro h
    obtain ⟨s,t,p,r,_⟩ := (recognition_solution k j cells).mp ((point_pair_iff k j).mp h)
    have v := r.points
    exact ⟨s,t,p,v,fun _ _ _ _ u => u.unique v,v.observed.2.2.2.1,
      v.observed.2.2.2.2,v.cycle⟩
  · rintro ⟨_,_,_,h,_⟩
    exact h.observed.1

theorem point_witness (s t : Bool) :
    ∃ (X : Type) (k j : X → X → X), PointPair k j ∧
      (Negative k ↔ s=false) ∧ (Negative j ↔ t=false) := by
  obtain ⟨k,j,h,_,a,b⟩ := mixed_witness s t
  exact ⟨_,k,j,(point_pair_iff k j).mpr h,a,b⟩

#print axioms PointFoundations
#print axioms PointCycle
#print axioms point_solution
#print axioms point_witness
end Concise.NativeIncidenceDiagram
