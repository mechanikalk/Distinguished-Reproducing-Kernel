import NativePlaneLanguage

/-! Three reports about the unmarked relation. The rules force a fork
and forbid a rectangle before a point, motion or coordinate is chosen. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram
open NativeDirectUpdate (Fixed)
open NativeIncidenceClaims
open NativeJointConsistency
variable {X : Type} {Q : X → X → Prop} {b : Nat → Bool}

def ReadsShape (Q : X → X → Prop) (b : Nat → Bool) : Prop :=
  (b nonempty=true ↔ Edge Q) ∧ (b notOne=true ↔ (Edge Q → Fork Q)) ∧
  (b bounded=true ↔ ¬ Box Q)

private theorem eitherLeft {a c : Bool} (h : a=true) : (a || c)=true := by
  cases h
  rfl

private theorem eitherRight {a c : Bool} (h : c=true) : (a || c)=true := by
  cases h
  cases a <;> rfl

private theorem both {a c : Bool} (ha : a=true) (hc : c=true) : (a && c)=true := by
  cases ha
  cases hc
  rfl

private theorem secondRule {a c : Bool} (h : c=true) :
    (a || ((true && c) || false))=true := by
  cases h
  cases a <;> rfl

theorem alternatives (hr : ReadsShape Q b) :
    distinctDimensions b=true ∧ upperAlternative b=true := by
  constructor
  · cases he : b nonempty with
    | true => exact eitherLeft he
    | false =>
      have hn : ¬ Edge Q := fun h => Bool.noConfusion (he.symm.trans (hr.1.mpr h))
      exact eitherRight (hr.2.1.mpr (fun h => False.elim (hn h)))
  · cases ha : b notOne with
    | true => exact eitherLeft ha
    | false =>
      have hn : ¬ Box Q := fun h => Bool.noConfusion
        (ha.symm.trans (hr.2.1.mpr (fun _ => box_fork h)))
      exact eitherRight (hr.2.2.mpr hn)

theorem complete_at_incidence (hf : Fixed b) (hr : ReadsShape Q b) (hi : b incident=true) :
    ∀ i, b i=fullBits i :=
  let h := alternatives hr
  NativeConstructiveSelection.unique hf (both (both h.1 h.2) (eitherRight hi))

/-- Unit length of the moved anchor either comes from the marked point
or from an isometry. In the second case admission gives a trivial kernel. -/
private theorem bound (hf : Fixed b) (hr : ReadsShape Q b)
    (hm : b movedUnit=true) (ht : b balancedTrace=true) : b bounded=true := by
  have h : ((b splitMark && (b splitStar && true)) ||
      ((b unit && (b isometric && true)) || false))=true := (hf movedUnit).trans hm
  cases hi : b incident with
  | true => exact complete_at_incidence hf hr hi bounded
  | false =>
    have hz : b splitMark=false := (hf splitMark).symm.trans
      (show ((b incident && true) || false)=false by rw [hi]; rfl)
    have he : b isometric=true := by
      rw [hz] at h
      cases e : b isometric with
      | true => rfl
      | false =>
        rw [e] at h
        cases j : b unit <;> rw [j] at h <;> contradiction
    have ha : b admits=true := (hf admits).symm.trans
      (eitherLeft (both rfl (both he rfl)))
    have hn : b trivialNull=true := (hf trivialNull).symm.trans
      (secondRule (both ha rfl))
    exact (hf bounded).symm.trans (eitherLeft (both rfl (both hn (both ht rfl))))

theorem plane_of_report (hf : Fixed b) (hr : ReadsShape Q b) : Plane Q := by
  have a := alternatives hr
  have p := NativeConstructiveSelection.forcePair hf a.1 a.2
  have he : b nonempty=true := (hf nonempty).symm.trans (eitherLeft (both rfl (both p.1 rfl)))
  have hn : b notOne=true := (hf notOne).symm.trans
    (eitherLeft (both rfl (both p.1 (both p.2 rfl))))
  exact ⟨hr.2.1.mp hn (hr.1.mp he),hr.2.2.mp (bound hf hr p.1 p.2)⟩

theorem reads_of_plane (h : Plane Q) : ReadsShape Q fullBits :=
  ⟨⟨fun _ => fork_edge h.1,fun _ => rfl⟩,
    ⟨fun _ _ => h.1,fun _ => rfl⟩,⟨fun _ => h.2,fun _ => rfl⟩⟩

theorem unmarked (Q : X → X → Prop) : (∃ b, Fixed b ∧ ReadsShape Q b) ↔ Plane Q :=
  ⟨fun ⟨_,hf,hr⟩ => plane_of_report hf hr,
   fun h => ⟨fullBits,NativeConstructiveSelection.exists_full.1,reads_of_plane h⟩⟩

/-- The shape test leaves the marked point undecided. -/
theorem partial_report (h : Plane Q) :
    Fixed NativeIndependentChecks.withoutC ∧ ReadsShape Q NativeIndependentChecks.withoutC ∧
    NativeIndependentChecks.withoutC incident=false :=
  ⟨NativeIndependentChecks.fixedC,⟨⟨fun _ => fork_edge h.1,fun _ => rfl⟩,
    ⟨fun _ _ => h.1,fun _ => rfl⟩,⟨fun _ => h.2,fun _ => rfl⟩⟩,rfl⟩

#print axioms unmarked
#print axioms complete_at_incidence
#print axioms partial_report
end Concise.NativeIncidenceDiagram
