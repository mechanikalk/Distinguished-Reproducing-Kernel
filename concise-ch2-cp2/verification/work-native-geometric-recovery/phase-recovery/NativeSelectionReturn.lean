import NativeSelectionChart

/-! A carried predecessor and its exact pullback constrain one and the same
trace-shifted generator. A null vector is detected by two in-chart probes.
Neither unitarity nor a rank bound is supplied. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeSelection
open NativeCompletedScalarAlgebra
variable {m : Nat}

def pairTrace (u v : Vec m) : Scalar :=
  sum m (fun i => u i*star (v i)-v i*star (u i))

def generatorTrace (u v : Vec m) : Scalar :=
  sum m (fun i => (u i*star (v i)-v i*star (u i))+pairTrace u v)

def generator (u v x : Vec m) : Vec m :=
  fun i => overlap x v * u i - overlap x u * v i + pairTrace u v * x i

theorem trace_formula (u v : Vec m) :
    generatorTrace u v=((m+1 : Nat) : Scalar)*pairTrace u v := by
  unfold generatorTrace
  rw [sum_add,sum_const]
  have he : ((m+1 : Nat) : Scalar)=(m : Scalar)+1 := NativeCauchyScalars.natValue_succ m
  rw [he]
  unfold pairTrace
  grind

theorem balanced (u v : Vec m) (ht : generatorTrace u v=0) : pairTrace u v=0 := by
  rw [trace_formula,mul_eq_zero_iff] at ht
  exact ht.resolve_left (NativeCauchyScalars.cast_nat_ne_zero (Nat.succ_ne_zero m))

theorem overlap_smul_left (a : Scalar) (x y : Vec m) :
    overlap (smul a x) y = a*overlap x y := by
  have h := overlap_scale a 1 x y
  rw [star_one,show smul 1 y=y from by funext i; unfold smul; grind] at h
  grind

theorem generator_smul (u v x : Vec m) (a : Scalar) :
    generator u v (smul a x)=smul a (generator u v x) := by
  funext i
  simp only [generator,overlap_smul_left,smul]
  grind

def axis (j : Fin m) (a : Scalar) : Vec m := fun i => if i=j then a else 0

theorem overlap_axis (x : Vec m) (j : Fin m) (a : Scalar) :
    overlap x (axis j a) = x j*star a := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · unfold overlap axis
      simp only [sum,if_true,Fin.succ_ne_zero,if_false,star_zero]
      rw [show (fun i : Fin n => x i.succ*0)=(fun _ => 0) from by funext; grind,sum_zero]
      grind
    · have h := ih (fun i => x i.succ) j
      unfold overlap axis at *
      simp only [sum,Ne.symm (Fin.succ_ne_zero j),if_false,star_zero,Fin.succ_inj]
      rw [h]
      grind

theorem dual_probe (x : Vec m) (hx : x ≠ zeroVec m) :
    ∃ y : Vec m, overlap x y=1 := by
  classical
  have hex : ∃ i, x i ≠ 0 := by
    apply Classical.byContradiction
    intro h
    exact hx (funext (fun i => Classical.byContradiction (fun hi => h ⟨i,hi⟩)))
  obtain ⟨i,hi⟩ := hex
  refine ⟨axis i (star ((x i)⁻¹)),?_⟩
  rw [overlap_axis,star_involutive]
  exact NativeCauchyScalarInverse.mul_inverse_cancel _ hi

def Returns (face : Bool) (u v : Vec m) : Prop :=
  ∀ x y, Chart face x → Chart face y →
    kernel face (generator u v x) (generator u v y)=kernel face x y

theorem kernel_zero (face : Bool) (y : Vec m) : kernel face (zeroVec m) y=1 := by
  unfold kernel
  rw [overlap_zero]
  cases face <;> simp only [profile,Bool.false_eq_true,if_false,if_true,
    show (1 : Scalar)-0=1 by grind,show (1 : Scalar)+0=1 by grind,Lean.Grind.Semiring.one_pow]
  exact NativeCauchyScalarInverse.inverse_one

theorem separating_probe (face : Bool) (x : Vec m) (hx : x ≠ zeroVec m) :
    ∃ (q : Rat) (y : Vec m), Chart face (smul (rat q) x) ∧ Chart face y ∧
      kernel face (smul (rat q) x) y ≠ 1 := by
  obtain ⟨y,hy⟩ := dual_probe x hx
  cases face with
  | true =>
    obtain ⟨q,hq,h1,h2⟩ := small_pair true x y
    refine ⟨q,smul (rat q) y,h1,h2,?_⟩
    change (1+overlap _ _)^(m+1) ≠ (1 : Scalar)
    rw [overlap_scale,rat_star,hy,← rat_mul,show rat (q*q)*1=rat (q*q) by grind]
    exact rat_probe_ne_one q hq m
  | false =>
    let z := smul (-1) y
    have hz : overlap x z= -1 := by
      have h := overlap_scale 1 (-1) x y
      rw [show smul 1 x=x from by funext; unfold smul; grind,star_neg,star_one,hy] at h
      exact h.trans (by grind)
    obtain ⟨q,hq,h1,h2⟩ := small_pair false x z
    refine ⟨q,smul (rat q) z,h1,h2,?_⟩
    change ((1-overlap _ _)^(m+1))⁻¹ ≠ (1 : Scalar)
    rw [overlap_scale,rat_star,hz,← rat_mul,show 1-rat (q*q)*(-1)=1+rat (q*q) by grind]
    intro h
    have hi := congrArg NativeCauchyScalarInverse.inverse h
    exact rat_probe_ne_one q hq m
      ((NativeCauchyScalarInverse.inverse_inverse _).symm.trans
        (hi.trans NativeCauchyScalarInverse.inverse_one))

theorem no_null_vector (face : Bool) (u v : Vec m) (hr : Returns face u v)
    (x : Vec m) (h : generator u v x=zeroVec m) : x=zeroVec m := by
  apply Classical.byContradiction
  intro hx
  obtain ⟨q,y,hx',hy,hne⟩ := separating_probe face x hx
  have he := hr _ _ hx' hy
  rw [generator_smul,h,show smul (rat q) (zeroVec m)=zeroVec m from by
    funext i; unfold smul zeroVec; grind,kernel_zero] at he
  exact hne he.symm

end Concise.NativeSelection
