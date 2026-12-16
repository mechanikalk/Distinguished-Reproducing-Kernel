import NativeCarriedConvolution

/-! Concrete nonempty models of the sampling rule. The two coordinate
samples reproduce the degree-one real kernel exactly. On the identical
points and the identical sampler, higher homogeneous powers fail. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1300000
namespace Concise.NativeFiniteSampling
open NativeCompletedScalarAlgebra
open NativeSampling
open NativeCarriedConvolution
universe u
variable {Ω : Type u}

abbrev Weight := {w : Scalar // Nonneg w}

def total (l : List (Ω × Weight)) (f : Ω → Scalar) : Scalar :=
  l.foldr (fun p z => p.2.val*f p.1+z) 0

theorem total_add (l : List (Ω × Weight)) (f g : Ω → Scalar) :
    total l (fun x => f x+g x)=total l f+total l g := by
  induction l with
  | nil => change (0 : Scalar)=0+0; grind only
  | cons p l ih =>
    unfold total at *
    simp only [List.foldr_cons,ih]
    grind only

theorem total_scale (l : List (Ω × Weight)) (c : Scalar) (f : Ω → Scalar) :
    total l (fun x => c*f x)=c*total l f := by
  induction l with
  | nil => change (0 : Scalar)=c*0; grind only
  | cons p l ih =>
    unfold total at *
    simp only [List.foldr_cons,ih]
    grind only

theorem total_positive (l : List (Ω × Weight)) (f : Ω → Scalar) (h : ∀ x, Nonneg (f x)) :
    Nonneg (total l f) := by
  induction l with
  | nil => exact nonneg_zero
  | cons p l ih => exact (p.2.property.mul (h _)).add ih

def sampler (l : List (Ω × Weight)) : Sampling Ω where
  eval f a := total l f=a
  unique := fun h k => h.symm.trans k
  add := by
    intro f g a b h k
    rw [← h,← k]
    exact total_add _ _ _
  scale := by
    intro c f a h
    exact (total_scale l c f).trans (congrArg (c * ·) h)
  positive := by
    intro f a h hf
    rw [← h]
    exact total_positive _ _ hf

def both := sampler [(false,⟨1,nonneg_one⟩),(true,⟨1,nonneg_one⟩)]

theorem both_eval (f : Bool → Scalar) : both.eval f (f false + f true) := by
  change 1*f false+(1*f true+0)=_
  grind only

def axes (s : Bool) : RealPoint 2 :=
  if s then ⟨fun i => if i=0 then 0 else 1,by
    intro i
    dsimp only
    split <;> first | exact star_zero | exact star_one⟩
  else ⟨_,NativeRealKernel.e_real 0 0 star_zero⟩

theorem linear_admits : Admits (realRule 0 1 both axes) := by
  apply (real_iff _ _ _ _).mpr
  refine ⟨fun t => (axes t).property,?_⟩
  intro x y _ _
  apply both.congr (both_eval (fun s => NativeRealKernel.kernel 1 x (axes s).val *
    NativeRealKernel.kernel 1 (axes s).val y)) (fun _ => rfl)
  change (x 0*1+(x 1*0+0))^1*(1*y 0+(0*y 1+0))^1+
    (x 0*0+(x 1*1+0))^1*(0*y 0+(1*y 1+0))^1=(x 0*y 0+(x 1*y 1+0))^1
  grind only

theorem comparison (p : Nat) (hp : 2≤p) :
    Admits (realRule 0 1 both axes) ∧ ¬ Admits (realRule 0 p both axes) :=
  ⟨linear_admits,real_empty _ _ hp _ _⟩

end Concise.NativeFiniteSampling
