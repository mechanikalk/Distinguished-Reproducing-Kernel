import NativeFourFamilySearch

/-! Dropping each compact observation or dropping admission gives a
concrete counterexample in a different dimension. All responses refer to
the same vector and its iterates by the same candidate generator. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeReturnObservations
open NativeSelection NativeCompletedScalarAlgebra
open NativeJointDimension (e twist twist_action twist_admits e_unit)
open NativeCauchyScalars (imag)
open NativeCompletedPhaseCoverage (imag_square)

theorem one_dimensional_control :
    Admits true e twist ∧ kernel true (generator e twist (generator e twist e)) e=0 ∧
      kernel true (generator e twist e) e≠1 := by
  have hi := imag_square
  refine ⟨twist_admits true,?_,?_⟩
  · rw [twist_action,twist_action,kernel,overlap_smul_left,overlap_smul_left,e_unit]
    change (1+imag*(imag*1))^2=(0 : Scalar)
    grind only
  · rw [twist_action,kernel,overlap_smul_left,e_unit]
    change (1+imag*1)^2≠(1 : Scalar)
    have hn : (5 : Scalar)≠0 := NativeCauchyScalars.cast_nat_ne_zero (n:=5) (by decide)
    intro h
    have hh := congrArg (fun a : Scalar => a*a) h
    grind only

theorem zero_dimensional_control :
    let u := zeroVec 0
    Admits true u u ∧ kernel true (generator u u u) u=1 ∧
      kernel true (generator u u (generator u u u)) u≠0 := by
  intro u
  have h (x : Vec 0) : kernel true x u=1 :=
    NativeJointDimension.zero_constant ⟨x,Or.inl rfl⟩ ⟨u,Or.inl rfl⟩
  exact ⟨NativeJointDimension.zero_branch.2 true,h _,fun he => zero_ne_one (he.symm.trans (h _))⟩

def firstThree : Vec 3 := axis 0 1
def secondThree : Vec 3 := axis 1 1

theorem three_dimensional_control :
    let u := firstThree
    let v := secondThree
    kernel true (generator u v u) u=1 ∧
    kernel true (generator u v (generator u v u)) u=0 ∧ ¬ Admits true u v := by
  intro u v
  have h₀ : u 0=1 := rfl
  have h₁ : u 1=0 := rfl
  have k₀ : v 0=0 := rfl
  have k₁ : v 1=1 := rfl
  have hu : overlap u u=1 := by
    change overlap u (axis 0 1)=_
    rw [overlap_axis,h₀,star_one]
    grind only
  have hb : pairTrace u v=0 := by
    unfold pairTrace
    rw [show (fun i => u i*star (v i)-v i*star (u i))=(fun _ => 0) from by
      funext i
      have hi : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases hi with rfl|rfl|rfl
      · rw [h₀,k₀,star_zero]
        grind only
      · rw [h₁,k₁,star_zero]
        grind only
      · change (0 : Scalar)*star 0-0*star 0=0
        grind only,sum_zero]
  have hg (x : Vec 3) (i : Fin 3) : generator u v x i=x 1*u i-x 0*v i := by
    change overlap x (axis 1 1)*u i-overlap x (axis 0 1)*v i+pairTrace u v*x i=_
    rw [overlap_axis,overlap_axis,star_one,hb]
    grind only
  have hk (x : Vec 3) : kernel true x u=(1+x 0)^4 := by
    change (1+overlap x (axis 0 1))^4=_
    rw [overlap_axis,star_one]
    grind only
  refine ⟨?_,?_,?_⟩
  · rw [hk,hg,h₀,h₁,k₀]
    grind only
  · rw [hk,hg,hg,hg,h₀,h₁,k₀,k₁]
    grind only
  · intro h
    have ht : generatorTrace u v=0 := by rw [trace_formula,hb]; grind only
    have he : 3=2 := dimension_of_selected (u := u) (v := v) (face := true) ⟨hu,ht,h⟩
    contradiction

theorem independent_returns :
    (∃ u v : Vec 1, Admits true u v ∧
      kernel true (generator u v (generator u v u)) u=0 ∧ kernel true (generator u v u) u≠1) ∧
    (∃ u v : Vec 0, Admits true u v ∧
      kernel true (generator u v u) u=1 ∧ kernel true (generator u v (generator u v u)) u≠0) ∧
    (∃ u v : Vec 3, kernel true (generator u v u) u=1 ∧
      kernel true (generator u v (generator u v u)) u=0 ∧ ¬ Admits true u v) :=
  ⟨⟨e,twist,one_dimensional_control⟩,⟨zeroVec 0,zeroVec 0,zero_dimensional_control⟩,
    ⟨firstThree,secondThree,three_dimensional_control⟩⟩

end Concise.NativeReturnObservations
