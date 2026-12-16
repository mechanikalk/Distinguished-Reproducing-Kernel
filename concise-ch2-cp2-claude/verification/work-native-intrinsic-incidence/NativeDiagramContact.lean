import NativeIncidenceDiagram

/-! Contact tests the pole at the second image and excludes incidences
on the radial through the first. The generator's skewness lets one
point of the affine line certify both conditions in every dimension. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeSelection NativeCompletedScalarAlgebra
open NativeRelationSelection (orthogonal)
open NativeIncidencePlane (Radial)
open NativeIncidence (line line_overlap)
open NativeReturnObservations (generator_skew overlap_star)
variable {m : Nat}

private theorem scaled (g : Vec m) (t : Scalar) : Radial orthogonal g (smul t g) := by
  by_cases h : t=1
  · left
    funext i
    unfold smul
    grind only
  · right
    rintro ⟨y,ha,hb⟩
    unfold orthogonal at ha hb
    rw [overlap_smul_left] at hb
    exact h (by grind only)

private theorem absent (g u : Vec m)
    (h : ∀ z, Radial orthogonal g z → ¬ orthogonal z u) : overlap g u=0 := by
  by_cases he : overlap g u=0
  · exact he
  have hi := NativeCauchyScalarInverse.inverse_mul_cancel (overlap g u) he
  apply False.elim
  apply h _ (scaled g (-(overlap g u)⁻¹))
  unfold orthogonal
  rw [overlap_smul_left]
  change (overlap g u)⁻¹*overlap g u=1 at hi
  grind only

private theorem reverse (x y : Vec m) (h : orthogonal x y) : orthogonal y x := by
  have he := congrArg star (show 1+overlap x y=0 from h)
  rw [star_add,star_one,overlap_star,star_zero] at he
  exact he

/-- The unit norm supplies its own dual probe. Adjusting its negative
in the anchor direction reaches a common incident point. -/
private theorem avoid (g u : Vec m) (hg : overlap g g=1) (ho : overlap g u=0)
    (x : Vec m) (hx : Radial orthogonal g x) : ¬ orthogonal x u := by
  intro hu
  rcases hx with rfl|hn
  · unfold orthogonal at hu
    exact zero_ne_one (by grind only)
  have hux : 1+overlap u x=0 := reverse _ _ hu
  have hug : overlap u g=0 := by rw [← overlap_star,ho,star_zero]
  let c := 1-overlap g x
  let z : Vec m := fun i => (-1)*g i+c*u i
  have hz (y : Vec m) : overlap z y=(-1)*overlap g y+c*overlap u y := by
    unfold overlap
    rw [← sum_mul,← sum_mul,← sum_add]
    apply congrArg (sum m)
    funext i
    unfold z
    grind only
  apply hn
  refine ⟨z,reverse z g ?_,reverse z x ?_⟩
  · unfold orthogonal
    rw [hz,hg,hug]
    grind only
  · unfold orthogonal
    rw [hz]
    unfold c
    grind only

theorem contact_iff (u v : Vec m) : Contact orthogonal (generator u v) u ↔
    ∀ t, orthogonal (line u v t) u := by
  constructor
  · rintro ⟨ha,hb⟩ t
    unfold orthogonal at ha ⊢
    rw [generator_skew] at ha
    rw [line_overlap,absent _ _ hb]
    grind only
  · intro h
    have ht (t : Scalar) := h t
    unfold orthogonal at ht
    simp only [line_overlap] at ht
    have h₀ := ht 0
    have h₁ := ht 1
    have hg : overlap (generator u v u) (generator u v u)=1 := by grind only
    have ho : overlap (generator u v u) u=0 := by grind only
    refine ⟨?_,avoid _ _ hg ho⟩
    unfold orthogonal
    rw [generator_skew,hg]
    grind only

theorem contact_point (u v : Vec m) : Contact orthogonal (generator u v) u ↔
    orthogonal (line u v 1) u := by
  rw [contact_iff]
  refine ⟨fun h => h 1,?_⟩
  intro h t
  let g := generator u v u
  have hs : star (overlap g u)= -overlap g u := by
    rw [overlap_star]
    have he : overlap g u= -overlap u g := generator_skew u v u u
    grind only
  unfold orthogonal at h ⊢
  rw [line_overlap] at h ⊢
  have h₁ : 1+(-overlap g g+overlap g u)=0 := by unfold g; grind only
  have h₂ := congrArg star h₁
  rw [star_add,star_one,star_add,star_neg,overlap_star g g,hs,star_zero] at h₂
  have hz := ((mul_eq_zero_iff 2 (overlap g u)).mp (by grind only)).resolve_left
    NativeCauchyScalars.two_ne_zero
  change 1+(-overlap g g+t*overlap g u)=0
  grind only

#print axioms contact_iff
#print axioms contact_point
end Concise.NativeIncidenceDiagram
