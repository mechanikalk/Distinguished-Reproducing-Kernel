import NativePlaneLanguage

/-! The normals to a nonzero direction detect the determinant of a
point with that direction. Equal incidence on all these normals is
exactly equality of the two determinants. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeSelection NativeCompletedScalarAlgebra
open NativeIncidencePlane (Radial radial_iff)
open NativeRelationSelection (orthogonal affine_zeros_determine)

private theorem zero_along (d z k : Vec 2) (hd : d≠zeroVec 2)
    (hr : Radial orthogonal d z) (hk : overlap d k=0) : overlap z k=0 := by
  rw [radial_iff] at hr
  rw [overlap_two] at hk ⊢
  by_cases h : d 0=0
  · have h' : d 1≠0 := fun he => hd (vec_ext _ _ h he)
    exact ((mul_eq_zero_iff (d 1) _).mp (by grind only)).resolve_left h'
  · exact ((mul_eq_zero_iff (d 0) _).mp (by grind only)).resolve_left h

theorem normal_iff (d k : Vec 2) (hd : d≠zeroVec 2) :
    Normal orthogonal d k ↔ overlap d k=0 := by
  constructor
  · intro h
    by_cases he : overlap d k=0
    · exact he
    let t := -(overlap d k)⁻¹
    have hr : Radial orthogonal d (smul t d) := by
      rw [radial_iff]
      unfold smul
      grind only
    have hi : (overlap d k)⁻¹*overlap d k=1 :=
      NativeCauchyScalarInverse.inverse_mul_cancel _ he
    apply False.elim
    apply h _ hr
    unfold orthogonal t
    rw [overlap_smul_left]
    grind only
  · intro hk z hr he
    unfold orthogonal at he
    rw [zero_along _ _ _ hd hr hk] at he
    exact zero_ne_one (by grind only)

theorem parallel_iff (d x y : Vec 2) (hd : d≠zeroVec 2) :
    Parallel orthogonal d x y ↔ x 0*d 1-x 1*d 0=y 0*d 1-y 1*d 0 := by
  constructor
  · intro h
    apply affine_zeros_determine
    intro t
    let k := vec (star (t*d 1)) (star (-(t*d 0)))
    have he (p : Vec 2) : overlap p k=t*(p 0*d 1-p 1*d 0) := by
      rw [overlap_two]
      change p 0*star (star (t*d 1))+p 1*star (star (-(t*d 0)))=_
      rw [star_involutive,star_involutive]
      grind only
    have hn : Normal orthogonal d k := (normal_iff _ _ hd).mpr (by rw [he]; grind only)
    have hp := h k hn
    unfold orthogonal at hp
    rw [he,he] at hp
    exact hp
  · intro h k hn
    let z := vec (x 0-y 0) (x 1-y 1)
    have hr : Radial orthogonal d z := by
      rw [radial_iff]
      change d 0*(x 1-y 1)=d 1*(x 0-y 0)
      grind only
    have hz := zero_along d z k hd hr ((normal_iff _ _ hd).mp hn)
    rw [overlap_two] at hz
    change (x 0-y 0)*star (k 0)+(x 1-y 1)*star (k 1)=0 at hz
    unfold orthogonal
    rw [overlap_two,overlap_two]
    grind only

#print axioms normal_iff
#print axioms parallel_iff
end Concise.NativeIncidenceDiagram
