import NativeReplayPure

/-! All fixed interpretations have the same shape, with one proposition
controlling whether any address holds. This formulation needs no decision
about that proposition. Uniformly splitting all interpretations into
empty or full would decide excluded middle. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.Journal.Pure
open NativeClosureProof
variable {V W : Interpretation}

def active (P : Prop) : Interpretation := fun n => P ∧ n<35

theorem active_equation (P : Prop) : Equation (active P) := by
  intro n
  constructor
  · rintro ⟨h,hn⟩
    obtain ⟨r,hr,he,hb,_⟩ := up hn
    exact ⟨r,hr,he,fun j hj => ⟨h,hb j hj⟩⟩
  · rintro ⟨r,hr,rfl,hp⟩
    obtain ⟨hb,j,hj,_⟩ := down hr
    exact ⟨(hp j hj).1,hb⟩

theorem active_nonempty (P : Prop) : (∃ n, active P n) ↔ P :=
  ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨14,h,by decide⟩⟩

theorem active_chart (P : Prop) : active P 14 ↔ P :=
  ⟨And.left,fun h => ⟨h,by decide⟩⟩

theorem equation_iff :
    Equation V ↔ ∀ n, V n ↔ V 14 ∧ n<35 := by
  constructor
  · intro h n
    refine ⟨fun hn => ?_,fun hh => from_chart h hh.1 n hh.2⟩
    have hx : ∃ n, V n := ⟨n,hn⟩
    exact ⟨chart h hx,(nonempty_iff.mp ⟨h,hx⟩ n).mp hn⟩
  · intro h n
    constructor
    · intro hn
      obtain ⟨ha,hb⟩ := (h n).mp hn
      obtain ⟨r,hr,he,hp,_⟩ := up hb
      exact ⟨r,hr,he,fun j hj => (h j).mpr ⟨ha,hp j hj⟩⟩
    · rintro ⟨r,hr,rfl,hp⟩
      obtain ⟨hb,j,hj,_⟩ := down hr
      exact (h _).mpr ⟨((h j).mp (hp j hj)).1,hb⟩

theorem unique_at_chart (hv : Equation V) (hw : Equation W) :
    (∀ n, V n ↔ W n) ↔ (V 14 ↔ W 14) :=
  ⟨fun h => h 14,fun h n => (equation_iff.mp hv n).trans
    ((and_congr h Iff.rfl).trans (equation_iff.mp hw n).symm)⟩

def Split (V : Interpretation) := (∀ n, ¬ V n) ∨ (∀ n, V n ↔ n<35)

theorem split_iff (h : Equation V) : Split V ↔ V 14 ∨ ¬ V 14 := by
  constructor
  · intro hs
    exact hs.elim (fun hz => .inr (hz 14)) (fun hf => .inl ((hf 14).mpr (by decide)))
  · intro ha
    exact ha.elim (fun hp => .inr (nonempty_iff.mp ⟨h,14,hp⟩))
      (fun hn => .inl (fun n hv => hn (chart h ⟨n,hv⟩)))

theorem split_decidable (h : Equation V) [Decidable (V 14)] : Split V := by
  cases (inferInstance : Decidable (V 14)) with
  | isTrue ht => exact (split_iff h).mpr (.inl ht)
  | isFalse hf => exact (split_iff h).mpr (.inr hf)

theorem split_iff_em :
    (∀ V, Equation V → Split V) ↔ (∀ P : Prop, P ∨ ¬ P) := by
  constructor
  · intro h P
    have hp := active_equation P
    exact ((split_iff hp).mp (h _ hp)).imp (active_chart P).mp
      (fun hn hh => hn ((active_chart P).mpr hh))
  · exact fun h V hv => (split_iff hv).mpr (h (V 14))

#print axioms active_equation
#print axioms active_nonempty
#print axioms equation_iff
#print axioms unique_at_chart
#print axioms split_iff
#print axioms split_decidable
#print axioms split_iff_em
end Concise.NativeIncidenceDiagram.Journal.Pure
