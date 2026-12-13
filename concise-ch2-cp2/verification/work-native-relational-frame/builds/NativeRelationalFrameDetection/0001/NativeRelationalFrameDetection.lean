import NativeProjectiveBalanceDual

/-! At the origin it suffices to detect empty rows using the two axes.
Translating that test to a radial point needs only one slide and an
action with the required unit image. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open Generation (Slide)
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop} {K : X → X → X → Prop}
variable {e f o a x : X}

def Detects (Q : X → X → Prop) (e f : X) :=
  ∀ x, (∀ t, Radial Q e t ∨ Radial Q f t → ¬ Q x t) → Origin Q x

theorem detects_spine (p : Spine Q e f o) : Detects Q e f := by
  intro x g
  have s : Same Q e x o := fun t r => ⟨fun h => (g t (.inl r) h).elim,
    fun h => (p.origin t h).elim⟩
  have u : Same Q f x o := fun t r => ⟨fun h => (g t (.inr r) h).elim,
    fun h => (p.origin t h).elim⟩
  exact fun t h => p.origin t ((p.separate s u t).mp h)

theorem detects_row (h : Detects Q e f) (sym : ∀ x y, Q x y → Q y x)
    (ho : Origin Q o) (ne : ¬ Origin Q e) (nf : ¬ Origin Q f)
    (m : Generation.Parallel Q M) (ma : M o a) (s : Same Q e a x) (t : Same Q f a x) :
    SameRow Q a x := by
  obtain ⟨y,my⟩ := m.onto x
  have hy : Origin Q y := by
    apply h
    rintro k (r|r) g
    · exact ho k (((m.compare ne ma my).mpr s k r).mpr g)
    · exact ho k (((m.compare nf ma my).mpr t k r).mpr g)
  intro k
  have test (nk : ¬ Origin Q k) : Q a k ↔ Q x k :=
    (m.compare nk ma my).mp (fun z _ => ⟨fun w => (ho z w).elim,
      fun w => (hy z w).elim⟩) k (.inl rfl)
  exact ⟨fun g => (test (fun r => r a (sym a k g))).mp g,
    fun g => (test (fun r => r x (sym x k g))).mpr g⟩

theorem radial_motion (s : ∃ M, Slide (KernelEdges K) f M ∧ M o e)
    (act : ∃ M N, Action K o M N ∧ M e a) :
    ∃ M, Generation.Parallel (KernelEdges K) M ∧ M o a := by
  obtain ⟨_,m,me⟩ := s
  obtain ⟨_,_,j,ea⟩ := act
  exact ⟨_,parallel_join m.toParallel j.reverse.rows,e,me,ea⟩

#print axioms Detects
#print axioms detects_spine
#print axioms detects_row
#print axioms radial_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
