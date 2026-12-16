import NativePolarCodes

/-! Every pair of rational coordinates has a common positive denominator.
Codes need no coprimality test and are not required to be unique. -/
set_option genInjectivity false
set_option maxHeartbeats 1600000
namespace Concise.NativeIncidenceDiagram.GaussianCode
open NativeCauchyScalarCompleteness (radius)

private theorem common_den (q : Rat) (m d : Nat) (hm : m≠0) (he : d+1=q.den*m) :
    ((q.num*(m : Int) : Int) : Rat)/((d : Rat)+1)=q := by
  have hd : (d : Rat)+1=((q.den*m : Nat) : Rat) := by
    rw [← he,Rat.natCast_add]
    rfl
  have hn : q*(q.den : Rat)=(q.num : Rat) := by
    have h := Rat.num_divInt_den q
    rw [Rat.divInt_eq_div,Rat.intCast_natCast] at h
    exact (congrArg (fun x => x*(q.den : Rat)) h.symm).trans
      (Rat.div_mul_cancel (fun hz => q.den_nz (Rat.natCast_eq_zero_iff.mp hz)))
  have hp : ((q.den*m : Nat) : Rat)≠0 :=
    fun hz => Nat.mul_ne_zero q.den_nz hm (Rat.natCast_eq_zero_iff.mp hz)
  rw [Rat.intCast_mul,Rat.intCast_natCast,← hn,Rat.mul_assoc,← Rat.natCast_mul,hd]
  exact Rat.mul_div_cancel hp

theorem onto (a : NativeGaussianRational.Scalar) : ∃ c : GaussianCode, c.value=a := by
  let d := a.re.den*a.im.den
  have h : d-1+1=d := Nat.sub_add_cancel (Nat.pos_of_ne_zero (Nat.mul_ne_zero a.re.den_nz a.im.den_nz))
  refine ⟨⟨a.re.num*(a.im.den : Int),a.im.num*(a.re.den : Int),d-1⟩,?_⟩
  exact NativeGaussianRational.Scalar.ext (common_den a.re _ _ a.im.den_nz h)
    (common_den a.im _ _ a.re.den_nz (h.trans (Nat.mul_comm _ _)))

def radiusCode (n : Nat) : GaussianCode := ⟨1,0,n⟩

theorem value_radiusCode (n : Nat) :
    (radiusCode n).value=NativeGaussianRational.ofRat (radius n) := by
  apply NativeGaussianRational.Scalar.ext
  · rfl
  · change (0 : Rat)/((n : Rat)+1)=0
    rw [Rat.div_def,Rat.zero_mul]

#print axioms onto
#print axioms radiusCode
#print axioms value_radiusCode
end Concise.NativeIncidenceDiagram.GaussianCode
