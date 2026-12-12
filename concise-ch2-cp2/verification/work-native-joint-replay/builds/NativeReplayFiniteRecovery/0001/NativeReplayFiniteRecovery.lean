import NativeReplayFinite

/-! Derive the imaginary square law and exclusion of zero positive
numerals from the joint agreement of drawings. If a positive numeral
N names zero, all the reciprocals of N*m+1 can be drawn at the unit.
They also name zero in the limit. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeIncidenceDiagram.LeanDrawings
open NativeIncidencePlane (Origin Radial Numeral Opposite Times)
open NativeGaussianRational (Scalar ofRat imag norm)
open NativeCauchyScalars (Sequence sequenceConstant ofSequence)
open NativeCauchyScalarCompleteness (radius radius_small radius_positive)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

private theorem fractions_zero (n : Nat) :
    NativeCauchyScalars.Equivalent (sequenceConstant 0).values
      (fun m => ofRat (radius ((n+1)*m))) := by
  intro ε he
  obtain ⟨N,hN⟩ := radius_small ε he
  obtain ⟨M,hM⟩ := radius_small 1 (by decide)
  refine ⟨N+M,fun m hm => ?_⟩
  have hb : m ≤ (n+1)*m := by rw [Nat.succ_mul]; omega
  have hp := radius_positive ((n+1)*m)
  have hs := hM ((n+1)*m) (by omega)
  have ht := hN ((n+1)*m) (by omega)
  have hu := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hs) (Rat.le_of_lt hp)
  change (0+ -radius ((n+1)*m))*(0+ -radius ((n+1)*m))+(0+ -0 : Rat)*(0+ -0 : Rat)<ε
  grind only

private theorem reciprocal (n : Nat) :
    ofRat (radius n)=(((n+1 : Nat) : Scalar))⁻¹ := by
  rw [radius,show (1 : Rat)/((n : Rat)+1)=((n : Rat)+1)⁻¹ by grind,
    NativeGaussianFractionPresentation.ofRat_inv]
  change NativeGaussianRational.inv (ofRat ((n : Rat)+1))=
    NativeGaussianRational.inv (ofRat (((n+1 : Nat) : Rat)))
  rw [Rat.natCast_add]
  rfl

variable (h : LeanDrawings Q e f i)
include h

theorem times_one : Times Q e f e e e := by
  obtain ⟨_,_,z,_,g,_⟩ := h.sum e e ⟨.one,rfl⟩ ⟨.one,rfl⟩
  exact ⟨z,z,g,g,.inl rfl⟩

theorem unit : ¬ Origin Q e := by
  have he : DrawPair Q e f i e e := ⟨⟨.one,rfl⟩,⟨.one,rfl⟩,h.fixOne⟩
  exact (h.cancel _ _ _ he h.times_one).1

variable (unique : ∀ {a x y}, Named Q e f i a x → Named Q e f i a y → x=y)
include unique

theorem square : ∃ j, Opposite Q e f e j ∧ Times Q e f i i j := by
  obtain ⟨j,hj⟩ := h.times Written.imag Written.imag
  have hm : Written Q e f i (-1 : Scalar) j := by
    have hsq : imag*imag= -1 := NativeGaussianRational.imag_square
    rw [← hsq]
    exact Written.imag.mul Written.imag hj
  obtain ⟨z,hz⟩ := h.plus Written.one hm
  have hs : Written Q e f i 0 z := by
    rw [show (0 : Scalar)=1+ -1 by grind only]
    exact Written.one.add hm hz
  obtain ⟨o,ho⟩ := h.origin
  have he : z=o := unique hs.named (Written.zero ho).named
  exact ⟨j,⟨z,he.symm ▸ ho,hz⟩,hj⟩

private theorem progression (n : Nat) {o : X} (ho : Origin Q o)
    (hn : Written Q e f i ((n+1 : Nat) : Scalar) o) (m : Nat) :
    Written Q e f i (ofRat (radius ((n+1)*m))) e := by
  obtain ⟨x,hx⟩ := h.numeral m
  have hw : Written Q e f i (m : Scalar) x := written_numeral hx
  obtain ⟨p,hp⟩ := h.times hn hw
  have hp0 := (Written.zero ho).mul hw hp
  rw [show (0 : Scalar)*(m : Scalar)=0 by grind only] at hp0
  have hpN := hn.mul hw hp
  obtain ⟨s,hs⟩ := h.plus hpN Written.one
  have hs1 := hp0.add Written.one hs
  rw [show (0 : Scalar)+1=1 by grind only] at hs1
  have he : s=e := unique hs1.named Written.one.named
  have hsN := hpN.add Written.one hs
  have hc : ((n+1 : Nat) : Scalar)*(m : Scalar)+1=(((n+1)*m+1 : Nat) : Scalar) := by
    change ofRat (((n+1 : Nat) : Rat))*ofRat ((m : Rat))+ofRat 1=
      ofRat ((((n+1)*m+1 : Nat) : Rat))
    rw [← NativeGaussianRational.ofRat_mul,← NativeGaussianRational.ofRat_add,
      Rat.natCast_add ((n+1)*m) 1,Rat.natCast_mul]
    rfl
  rw [he,hc] at hsN
  rw [reciprocal]
  exact hsN.inv (NativeGaussianRational.cast_nat_ne_zero (Nat.succ_ne_zero _)) h.times_one

theorem positive (n : Nat) (x : X) (hx : Numeral Q e f (n+1) x) : ¬ Origin Q x := by
  intro ho
  have ha := fractions_zero n
  let seq : Sequence := ⟨fun m => ofRat (radius ((n+1)*m)),NativeCauchyScalars.cauchy_of_equivalent
    (sequenceConstant 0).cauchy ha⟩
  have named : Named Q e f i (NativeCauchyScalars.embed 0) e :=
    ⟨seq,fun _ => e,((NativeCauchyScalars.ofSequence_eq_iff (sequenceConstant 0) seq).mpr ha).symm,
      h.progression unique n ho (written_numeral hx),stationary e⟩
  exact h.unit ((unique named (Written.zero ho).named).symm ▸ ho)

theorem finite : FiniteDrawings Q e f i := by
  refine ⟨⟨h.origin,h.square unique,h.sum,h.product,h.fixZero,h.fixOne,h.reverseImag,
    h.liftNeg,h.liftAdd,h.liftMul⟩,?_,h.liftInv⟩
  intro n
  obtain ⟨x,hx⟩ := h.numeral (n+1)
  have hd : Drawn Q e f i x := (written_numeral hx).drawn
  obtain ⟨y,hy⟩ := h.invert hd (h.positive unique n x hx)
  exact ⟨x,y,hx,hy⟩

theorem total (a : Scalar) : ∃ x, Written Q e f i a x := (h.finite unique).total a

#print axioms times_one
#print axioms unit
#print axioms square
#print axioms positive
#print axioms finite
#print axioms total
end Concise.NativeIncidenceDiagram.LeanDrawings
