import NativePolarSequences
import NativePolarConjugation

/-! Interleave readings of equivalent sequences to identify their
limits. A reciprocal then recovers the other end of a polar edge
from a reading of either endpoint. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
open NativeIncidencePlane (Origin Radial Times Inverse)
open NativeCauchyScalars (Sequence Cauchy Equivalent constant sequenceNeg)
open NativeCauchyInverseSequences (inverseValues inverse_cauchy mul_inverse_equivalent_one)
variable {X : Type} {Q : X → X → Prop} {e f i x y : X} {a b : Sequence}

private def alternating {A : Type} (u v : Nat → A) (n : Nat) :=
  if n%2=0 then u (n/2) else v (n/2)

private theorem alternating_cauchy (he : Equivalent a.values b.values) :
    Cauchy (alternating a.values b.values) := by
  apply NativeCauchyScalars.cauchy_of_equivalent a.cauchy
  intro ε hε
  have hd : 0<ε/8 := by grind only
  obtain ⟨N,hN⟩ := a.cauchy _ hd
  obtain ⟨M,hM⟩ := he _ hd
  refine ⟨2*(N+M),fun n hn => ?_⟩
  have hu := hN n (n/2) (by omega) (by omega)
  unfold alternating
  split
  · grind only
  · have hv := hM (n/2) (by omega)
    have ht := NativeCauchyScalars.norm_sub_triangle (a.values n) (a.values (n/2)) (b.values (n/2))
    grind only

variable (h : Three Q e f i)
include h

theorem track_agree (hx : Tracks Q e f i a x) (hy : Tracks Q e f i b y)
    (he : Equivalent a.values b.values) : x=y := by
  obtain ⟨u,hu,lu⟩ := hx
  obtain ⟨v,hv,lv⟩ := hy
  let c : Sequence := ⟨alternating a.values b.values,alternating_cauchy he⟩
  have hc : Stream Q e f i c (alternating u v) := by
    intro n
    change Written Q e f i (alternating a.values b.values n) _
    unfold alternating
    split
    · exact hu _
    · exact hv _
  obtain ⟨z,hz⟩ := h.finishes (drawings_iff.mpr ⟨c,hc⟩)
  have even := hz.skip (fun n => 2*n) (by intro n; dsimp only; omega)
  have odd := hz.skip (fun n => 2*n+1) (by intro n; dsimp only; omega)
  rw [show (fun n => alternating u v (2*n))=u by
    funext n; rw [alternating,if_pos (by omega),show 2*n/2=n by omega]] at even
  rw [show (fun n => alternating u v (2*n+1))=v by
    funext n; rw [alternating,if_neg (by omega),show (2*n+1)/2=n by omega]] at odd
  exact (h.separated ⟨drawings_iff.mpr ⟨a,hu⟩,lu⟩ even).trans
    (h.separated ⟨drawings_iff.mpr ⟨b,hv⟩,lv⟩ odd).symm

theorem track_equivalent (he : Equivalent a.values b.values) :
    Tracks Q e f i a x ↔ Tracks Q e f i b x := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := h.track_total b
    exact (h.track_agree hx hy he).symm ▸ hy
  · intro hx
    obtain ⟨y,hy⟩ := h.track_total a
    exact h.track_agree hy hx he ▸ hy

theorem track_inverse_of_nonzero (hx : Tracks Q e f i a x) (nz : ¬ Equivalent a.values (constant 0)) :
    ∃ b y, Tracks Q e f i b y ∧ Inverse Q e f x y ∧ b.values = inverseValues a.values := by
  let b : Sequence := ⟨inverseValues a.values,inverse_cauchy a.cauchy nz⟩
  obtain ⟨y,hy⟩ := h.track_total b
  obtain ⟨z,hz,hm⟩ := h.track_mul hx hy
  have eq := h.track_agree hz Written.one.tracks (mul_inverse_equivalent_one a.cauchy nz)
  exact ⟨b,y,hy,eq ▸ hm,rfl⟩

theorem track_zero (hx : Tracks Q e f i a x) : Equivalent a.values (constant 0) ↔ Origin Q x := by
  constructor
  · intro he
    obtain ⟨_,ho⟩ := h.point.finite.origin
    exact (h.track_agree hx (Written.zero ho).tracks he).symm ▸ ho
  · intro ho
    apply Classical.byContradiction
    intro nz
    obtain ⟨_,_,_,inv,_⟩ := h.track_inverse_of_nonzero hx nz
    obtain ⟨_,p,r,pr,_⟩ := h.ground
    exact (p.factors_nonzero r pr inv (p.unit_from_reflection r)).1 ho

theorem track_inverse (hx : Tracks Q e f i a x) (hn : ¬ Origin Q x) :
    ∃ b y, Tracks Q e f i b y ∧ Inverse Q e f x y ∧ b.values = inverseValues a.values :=
  h.track_inverse_of_nonzero hx (fun he => hn ((h.track_zero hx).mp he))

/-- A common limit forces the difference sequence to represent
the origin, since a non-null sequence gives a right inverse. -/
theorem track_exact (hx : Tracks Q e f i a x) (hy : Tracks Q e f i b y) :
    Equivalent a.values b.values ↔ x=y := by
  refine ⟨h.track_agree hx hy,?_⟩
  rintro rfl
  obtain ⟨w,hw⟩ := h.track_total (sequenceNeg b)
  obtain ⟨z,hz,sz⟩ := h.track_add hx hw
  obtain ⟨t,ht,st⟩ := h.track_add hy hw
  obtain ⟨o,ho⟩ := h.point.finite.origin
  have to' : t=o := h.track_unique ht (Written.zero ho).tracks (fun n => by
    change b.values n + -b.values n = 0
    grind only)
  have zt := h.ground.2.moves.single ho sz st
  have zero := (h.track_zero hz).mpr ((zt.trans to').symm ▸ ho)
  intro ε hε
  obtain ⟨N,hN⟩ := zero ε hε
  refine ⟨N,fun n hn => ?_⟩
  have small := hN n hn
  change NativeGaussianRational.norm (a.values n + -b.values n - 0) < ε at small
  rw [show a.values n + -b.values n - 0 = a.values n - b.values n by grind only] at small
  exact small

theorem track_axis (hx : Radial Q e x) : ∃ a, Tracks Q e f i a x := by
  by_cases ho : Origin Q x
  · exact ⟨_,(Written.zero ho).tracks⟩
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨y,hy,hit⟩ := p.radial_hit r pr hx ho
  cases (h.point.code_arithmetic.drawing_tests h.point.limits).2 x y hx hy hit with
  | inl tx => exact reached_tracks.mp tx
  | inr ty =>
    obtain ⟨_,sy⟩ := reached_tracks.mp ty
    obtain ⟨u,su,hu⟩ := h.track_star sy
    obtain ⟨j,xu,opp⟩ := (hu.2.2 x hx).mp hit
    have un : ¬ Origin Q u := by
      obtain ⟨g,_,_,conj⟩ := p.conj_map r
      intro hz
      have yz := (g.origin y).mpr ((conj hu).symm ▸ hz)
      exact yz _ (p.grid.reverse _ _ hy hit)
    obtain ⟨_,v,sv,inv,_⟩ := h.track_inverse su un
    obtain ⟨w,sw,jv⟩ := h.track_mul (Written.one.neg opp).tracks sv
    have wx := p.mul_assoc r pr h.no_box xu inv jv (p.times_one r hx)
    exact ⟨_,wx ▸ sw⟩

#print axioms alternating_cauchy
#print axioms track_agree
#print axioms track_equivalent
#print axioms track_inverse_of_nonzero
#print axioms track_zero
#print axioms track_inverse
#print axioms track_exact
#print axioms track_axis
end Concise.NativeIncidenceDiagram.LocalBook.Three
