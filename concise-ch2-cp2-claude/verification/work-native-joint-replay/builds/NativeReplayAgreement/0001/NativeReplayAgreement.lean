import NativeReplayCompletion

/-! Restrict the interleaving argument of NativePolarStreams to
separation and convergence. It needs neither density nor arithmetic. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeCauchyScalars (Sequence ofSequence)
open NativeCompletedScalarAlgebra (Scalar)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

private def weave {A : Type} (u v : Nat → A) (n : Nat) :=
  if n%2=0 then u (n/2) else v (n/2)

private theorem weave_cauchy {a b : Sequence} (he : ofSequence a=ofSequence b) :
    NativeCauchyScalars.Cauchy (weave a.values b.values) := by
  apply NativeCauchyScalars.cauchy_of_equivalent a.cauchy
  intro ε hε
  have hd : 0<ε/8 := by grind only
  obtain ⟨N,hN⟩ := a.cauchy _ hd
  obtain ⟨M,hM⟩ := (NativeCauchyScalars.ofSequence_eq_iff _ _).mp he _ hd
  refine ⟨2*(N+M),fun n hn => ?_⟩
  have hu := hN n (n/2) (by omega) (by omega)
  unfold weave
  split
  · grind only
  · have hv := hM (n/2) (by omega)
    have ht := NativeCauchyScalars.norm_sub_triangle (a.values n) (a.values (n/2)) (b.values (n/2))
    grind only

/-- Interleaving forces agreement of all drawings of equivalent
Cauchy sequences. Only uniqueness for a single sequence is used. -/
theorem Finishes.agree (h : Finishes Q e f i) (sep : Separates Q e f i)
    {a b : Sequence} {u v : Nat → X} {x y : X} (he : ofSequence a=ofSequence b)
    (hu : Arrives Q e f i a u x) (hv : Arrives Q e f i b v y) : x=y := by
  let c : Sequence := ⟨weave a.values b.values,weave_cauchy he⟩
  have hc : Stream Q e f i c (weave u v) := by
    intro n
    change Written Q e f i (weave a.values b.values n) _
    unfold weave
    split
    · exact hu.1 _
    · exact hv.1 _
  obtain ⟨z,hz'⟩ := h (drawings_iff.mpr ⟨c,hc⟩)
  have hz := tends_iff.mp hz'
  have even : (fun n => weave u v (2*n))=u := by
    funext n
    rw [weave,if_pos (by omega),show 2*n/2=n by omega]
  have odd : (fun n => weave u v (2*n+1))=v := by
    funext n
    rw [weave,if_neg (by omega),show (2*n+1)/2=n by omega]
  have h₁ := hz.tail (fun n => 2*n) (by intro n; dsimp only; omega)
  have h₂ := hz.tail (fun n => 2*n+1) (by intro n; dsimp only; omega)
  rw [even] at h₁
  rw [odd] at h₂
  exact (sep hu.drawsTo (tends_iff.mpr h₁)).trans (sep hv.drawsTo (tends_iff.mpr h₂)).symm

def Coherent (Q : X → X → Prop) (e f i : X) :=
  ∀ {a x y}, Named Q e f i a x → Named Q e f i a y → x=y

theorem Finishes.coherent (h : Finishes Q e f i) (sep : Separates Q e f i) :
    Coherent Q e f i := by
  rintro a x y ⟨_,_,hx,hu⟩ ⟨_,_,hy,hv⟩
  exact Finishes.agree h sep (hx.trans hy.symm) hu hv

theorem RapidTests.coherent (r : RapidTests Q e f i)
    (d : LeanDrawings Q e f i) (p : LeanPencils Q e f) : Coherent Q e f i :=
  Finishes.coherent (r.finishes (r.separates d p)) (r.separates d p)

#print axioms Finishes.agree
#print axioms Finishes.coherent
#print axioms RapidTests.coherent
end Concise.NativeIncidenceDiagram
