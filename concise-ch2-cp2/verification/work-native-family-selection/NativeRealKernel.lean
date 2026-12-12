import NativeRealObstruction

/-! Ambient real homogeneous powers. The two-coordinate source probes
have zero tail. The sampling points are unrestricted in all coordinates. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1400000
namespace Concise.NativeRealKernel
open NativeCompletedScalarAlgebra
open NativeSampling
open NativeSelection (sum sum_zero)
universe u
abbrev Vec (m : Nat) := Fin m → Scalar
variable {m n : Nat} {Ω : Type u}

def Real (x : Vec m) := ∀ i, star (x i)=x i
def dot (x y : Vec m) := sum m (fun i => x i*y i)
def kernel (p : Nat) (x y : Vec m) := (dot x y)^p
def Reproduction (S : Sampling Ω) (p : Nat) (sample : Ω → Vec m) :=
  (∀ ω, Real (sample ω)) ∧ ∀ x y, Real x → Real y →
    S.eval (fun ω => kernel p x (sample ω)*kernel p (sample ω) y) (kernel p x y)

def e (n : Nat) (t : Scalar) : Vec (n+2) :=
  Fin.cases 1 (Fin.cases t (fun _ => 0))

theorem e_real (n : Nat) (t : Scalar) (ht : star t=t) : Real (e n t) := by
  intro i
  refine Fin.cases star_one (fun j => ?_) i
  exact Fin.cases ht (fun _ => star_zero) j

theorem dot_comm (x y : Vec m) : dot x y=dot y x := by
  apply congrArg (sum m)
  funext i
  grind only

theorem dot_probe (x : Vec (n+2)) (t : Scalar) : dot (e n t) x=x 0+t*x 1 := by
  change 1*x 0+(t*x 1+sum n (fun i => 0*x i.succ.succ))=_
  rw [show (fun i : Fin n => 0*x i.succ.succ)=(fun _ => 0) by funext; grind only, sum_zero]
  grind only

theorem target (n p : Nat) (s t : Scalar) : kernel p (e n s) (e n t)=(1+s*t)^p := by
  rw [kernel,dot_probe]
  rfl

theorem power_tests (S : Sampling Ω) (p : Nat) (sample : Ω → Vec (n+2))
    (h : Reproduction S p sample) (s t : Scalar) (hs : star s=s) (ht : star t=t) :
    S.eval (fun x => (sample x 0+s*sample x 1)^p*(sample x 0+t*sample x 1)^p)
      ((1+s*t)^p) := by
  apply S.congr (h.2 _ _ (e_real n s hs) (e_real n t ht)) _ (target n p s t)
  intro x
  rw [kernel,kernel,dot_probe,dot_comm _ (e n t),dot_probe]

theorem no_reproduction (S : Sampling Ω) (p : Nat) (hp : 2≤p)
    (sample : Ω → Vec (n+2)) : ¬ Reproduction S p sample :=
  fun h => NativeRealObstruction.no_power S p hp (fun x => sample x 0)
    (fun x => sample x 1) (power_tests S p sample h)

end Concise.NativeRealKernel
