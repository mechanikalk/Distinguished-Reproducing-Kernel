import NativeStepSolution

/-! On every nonvertical ray, a nonzero pairing can be normalized
to the polar value. Projection realizes the normalized point on
that ray. Incidence then identifies it with the original point.
For singular pairings or vertical rows, use the chord through an
axis intercept and three samples of its affine parameter. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Grid Radial common_of_det)
open NativeSelection (vec overlap_two)
open NativeRelationSelection (orthogonal)
open NativeCompletedScalarAlgebra
variable {X : Type} {Q : X → X → Prop} {e f : X} {s : Scalar → X}
  {a b c d : Scalar} {x y : X}

namespace LeanPencils
variable (p : LeanPencils Q e f) (sct : Projection Q e f) (h : AxisData Q e f s)

include p h in
theorem det_zero (hx : Grid Q e f (s a) (s b) x) (hy : Grid Q e f (s c) (s d) y)
    (hr : Radial Q x y) : a*d=b*c := by
  rcases hr with rfl|no
  · obtain ⟨rfl,rfl⟩ := p.labels h hx hy
    grind only
  apply Classical.byContradiction
  intro ne
  obtain ⟨z,h₁,h₂⟩ := common_of_det (vec a b) (vec c d) ne
  unfold orthogonal at h₁ h₂
  rw [overlap_two] at h₁ h₂
  obtain ⟨u,hu⟩ := h.make (z 0) (z 1)
  exact no ⟨u,p.lower h hx hu h₁,p.lower h hy hu h₂⟩

include p h sct in
theorem ray_scale (hx : Grid Q e f (s a) (s b) x) (ha : a≠0) (k : Scalar) :
    ∃ z, Grid Q e f (s (k*a)) (s (k*b)) z ∧ Radial Q z x := by
  obtain ⟨z,w,g,r,_⟩ := sct _ _ _ _ hx (fun hz => ha ((h.zero_iff _).mp hz.1))
    (h.radial (k*a))
  obtain ⟨u,rfl⟩ := h.spans w g.2.1
  have hd := p.det_zero h g hx r
  have he := ((mul_eq_zero_iff a (u-k*b)).mp (by grind only)).resolve_left ha
  have hu : u=k*b := by grind only
  exact ⟨z,hu ▸ g,r⟩

include p h sct in
theorem upper_regular (hx : Grid Q e f (s a) (s b) x) (hy : Grid Q e f (s c) (s d) y)
    (ha : a≠0) (hn : a*star c+b*star d≠0) (he : Q x y) :
    1+(a*star c+b*star d)=0 := by
  have hi := NativeCauchyScalarInverse.inverse_mul_cancel _ hn
  obtain ⟨z,g,r⟩ := p.ray_scale sct h hx ha (-(a*star c+b*star d)⁻¹)
  have hz := p.lower h g hy (by grind only)
  have eq := r.resolve_right (fun no => no ⟨y,hz,he⟩)
  obtain ⟨hu,hv⟩ := p.labels h (eq ▸ g) hx
  have hl : -(a*star c+b*star d)⁻¹=1 := by
    have hp := ((mul_eq_zero_iff a (-(a*star c+b*star d)⁻¹-1)).mp (by grind only)).resolve_left ha
    grind only
  grind only

/-- The two exceptional affine factors cannot cover all three samples.
The weighted sum of a quadratic at 1, -1, 2 with weights 3, 1, -1 is
three times its constant term. -/
private theorem three_samples (t u v : Scalar) (ht : t≠0) :
    ∃ k : Scalar, k≠0 ∧ t+k*u≠0 ∧ -1+k*v≠0 := by
  apply Classical.byContradiction
  intro bad
  have vanish (k : Scalar) (hk : k≠0) : (t+k*u)*(-1+k*v)=0 := by
    by_cases ha : t+k*u=0
    · grind only
    by_cases hb : -1+k*v=0
    · grind only
    exact False.elim (bad ⟨k,hk,ha,hb⟩)
  have p₁ := vanish 1 (Ne.symm zero_ne_one)
  have p₂ := vanish (-1) (fun hn => zero_ne_one (by grind only))
  have p₃ := vanish 2 NativeCauchyScalars.two_ne_zero
  have nz : (3 : Scalar)≠0 := NativeCauchyScalars.cast_nat_ne_zero (n:=3) (by decide)
  have ht' := ((mul_eq_zero_iff 3 t).mp (by grind only)).resolve_left nz
  exact ht ht'

include p h sct in
theorem upper (hx : Grid Q e f (s a) (s b) x) (hy : Grid Q e f (s c) (s d) y)
    (hc : c≠0) (he : Q x y) : 1+(a*star c+b*star d)=0 := by
  have hn : star c≠0 := fun hz => hc
    ((star_involutive c).symm.trans ((congrArg star hz).trans star_zero))
  have hi := NativeCauchyScalarInverse.inverse_mul_cancel _ hn
  let t := -(star c)⁻¹
  have ht : t*star c= -1 := by unfold t; grind only
  have nt : t≠0 := fun hz => zero_ne_one (by grind only)
  obtain ⟨k,hk,hx',hr⟩ := three_samples t (a-t) (1+(a*star c+b*star d)) nt
  obtain ⟨z,hz⟩ := h.make (t+k*(a-t)) (k*b)
  obtain ⟨u,hu⟩ := h.make (a-t) b
  obtain ⟨w,hw⟩ := h.make (k*(a-t)) (k*b)
  have start := p.axis h t
  have first := p.lower h start hy (by grind only)
  have last := p.lines _ _ _ _ _ _ _ (.inl (h.radial _)) first he
    (h.add_grid start hu hx (by grind only) (by grind only))
    (h.scale_grid hu hw k rfl rfl)
    (h.add_grid start hw hz rfl (by grind only))
  have balance : (t+k*(a-t))*star c+(k*b)*star d= -1+k*(1+(a*star c+b*star d)) := by
    grind only
  have hs := p.upper_regular sct h hz hy hx' (fun g => hr (balance.symm.trans g)) last
  exact ((mul_eq_zero_iff k (1+(a*star c+b*star d))).mp (by grind only)).resolve_left hk

end LeanPencils

theorem PencilMoves.upper (p : PencilMoves Q e f) (sct : Projection Q e f) (h : AxisData Q e f s)
    (hx : Grid Q e f (s a) (s b) x) (hy : Grid Q e f (s c) (s d) y)
    (hc : c≠0) (he : Q x y) : 1+(a*star c+b*star d)=0 :=
  p.grid.upper sct h hx hy hc he

#print axioms LeanPencils.det_zero
#print axioms LeanPencils.ray_scale
#print axioms LeanPencils.upper_regular
#print axioms LeanPencils.upper
#print axioms PencilMoves.upper
end Concise.NativeIncidenceDiagram
