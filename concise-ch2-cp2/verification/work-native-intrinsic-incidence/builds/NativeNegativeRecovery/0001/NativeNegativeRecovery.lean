import NativeKernelLanguage
import NativeRealizedRotation

/-! Recover the compact incidence relation from the negative readout
on the full chart. Its total reciprocal assigns zero at a zero argument.
Column negation changes the sign of the pairing, preserving radials,
parallelism and reflection without moving any row argument. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram
open NativeSelection NativeCompletedScalarAlgebra
open NativeIncidencePlane (ChartMap Origin Radial)
open NativeRelationSelection (orthogonal)
variable {X : Type} {Q R : X → X → Prop}

def NegativeIncidence (k : X → X → X) (x y : X) :=
  ∃ z, Reflect (Recovered k) x z ∧ Recovered k z y

private def Columns (Q R : X → X → Prop) := ∀ y, ∃ z, ∀ x, Q x y ↔ R x z

private theorem radial_columns (c : Columns R Q) {x y : X} :
    Radial Q x y → Radial R x y := by
  rintro (he|hn)
  · exact .inl he
  · right
    rintro ⟨z,hx,hy⟩
    obtain ⟨w,h⟩ := c z
    exact hn ⟨w,(h x).mp hx,(h y).mp hy⟩

private theorem parallel_columns (c : Columns R Q) {d x y : X}
    (h : Parallel Q d x y) : Parallel R d x y := by
  intro k hk
  obtain ⟨j,hj⟩ := c k
  have hn : Normal Q d j :=
    fun w hw hq => hk w (radial_columns c hw) ((hj w).mpr hq)
  exact (hj x).trans ((h j hn).trans (hj y).symm)

private theorem reflect_columns (c : Columns R Q) (d : Columns Q R) {x y : X} :
    Reflect Q x y → Reflect R x y := by
  rintro ⟨ha,z,w,hb,hc,hd,he⟩
  exact ⟨radial_columns c ha,z,w,fun h => hb (radial_columns d h),
    parallel_columns c hc,parallel_columns c hd,parallel_columns c he⟩

section
variable (C : ChartMap Q) {k : X → X → X} (hk : Readout Q C.E C.F false k)
include hk

private theorem entry (a b c d : Scalar) :
    k (C.xy a b) (C.xy c d)=C.axisPoint (((1+((-a)*star c+(-b)*star d))^3)⁻¹) := by
  symm
  apply (hk.1 _ _ _).mp
  exact ⟨_,(C.origin _).mpr rfl,C.xy (-a) (-b),(C.addPoint _ _ _ _ _).mpr
    ((C.xy_iff _ _ 0 0).mpr ⟨by grind only,by grind only⟩).symm,
    _,(volume_iff C _ _ _ _ _).mpr rfl,(C.reciprocal _ _).mpr rfl⟩

private theorem entry_zero (a b c d : Scalar) :
    k (C.xy a b) (C.xy c d)=C.axisPoint 0 ↔ a*star c+b*star d=1 := by
  have inv (z : Scalar) : z⁻¹=0 ↔ z=0 := by
    have hz : (0 : Scalar)⁻¹=0 := NativeCauchyScalarInverse.inverse_zero
    exact ⟨fun h => (show (z⁻¹)⁻¹=z from NativeCauchyScalarInverse.inverse_inverse z).symm.trans
      ((congrArg (fun t : Scalar => t⁻¹) h).trans hz),fun h => h.symm ▸ hz⟩
  have cube (z : Scalar) : z^3=0 ↔ z=0 := by
    rw [show z^3=z*z*z by grind only,mul_eq_zero_iff,mul_eq_zero_iff]
    exact ⟨fun h => h.elim (fun p => p.elim id id) id,fun h => .inr h⟩
  rw [entry C hk,C.axis_eq,inv,cube]
  grind only

private theorem constant_iff_origin (x : X) : ConstantRow k x ↔ Origin Q x := by
  constructor
  · intro h y hy
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    obtain ⟨c,d,rfl⟩ := C.exists_xy y
    rw [C.incident] at hy
    have hz : k (C.xy a b) (C.xy (-c) (-d))=C.axisPoint 0 :=
      (entry_zero C hk _ _ _ _).mpr (by rw [star_neg,star_neg]; grind only)
    have he := (entry_zero C hk a b 0 0).mp ((h _ _).trans hz)
    rw [star_zero] at he
    exact zero_ne_one (by grind only)
  · intro h z w
    obtain ⟨a,b,rfl⟩ := C.exists_xy z
    obtain ⟨c,d,rfl⟩ := C.exists_xy w
    rw [(C.origin _).mp h,ChartMap.axisPoint,entry C hk,entry C hk]
    rw [show -0*star a+ -0*star b=0 by grind only,
      show -0*star c+ -0*star d=0 by grind only]

theorem negative_xy (a b c d : Scalar) :
    Recovered k (C.xy a b) (C.xy c d) ↔ a*star c+b*star d=1 := by
  rw [Recovered,constant_iff_origin C hk,C.origin,entry_zero C hk]

private theorem negative_reflect (x z : X) : Reflect (Recovered k) x z ↔ Reflect Q x z := by
  have c : Columns (Recovered k) Q := by
    intro y
    obtain ⟨p,q,rfl⟩ := C.exists_xy y
    refine ⟨C.xy (-p) (-q),fun w => ?_⟩
    obtain ⟨a,b,rfl⟩ := C.exists_xy w
    rw [negative_xy C hk,C.incident,star_neg,star_neg]
    grind only
  have d : Columns Q (Recovered k) := by
    intro y
    obtain ⟨p,q,rfl⟩ := C.exists_xy y
    refine ⟨C.xy (-p) (-q),fun w => ?_⟩
    obtain ⟨a,b,rfl⟩ := C.exists_xy w
    rw [negative_xy C hk,C.incident,star_neg,star_neg]
    grind only
  exact ⟨reflect_columns d c,reflect_columns c d⟩

private theorem recover_at_chart (x y : X) : NegativeIncidence k x y ↔ Q x y := by
  let r : Relabel (@orthogonal 2) Q :=
    ⟨C.atPoint,C.inj,fun z => by
      obtain ⟨p,q,rfl⟩ := C.exists_xy z
      exact ⟨vec p q,rfl⟩,fun _ _ => (C.incidence _ _).symm⟩
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  obtain ⟨c,d,rfl⟩ := C.exists_xy y
  have opp : smul (-1) (vec a b)=vec (-a) (-b) := by
    apply vec_ext
    · change (-1)*a= -a
      grind only
    · change (-1)*b= -b
      grind only
  have test : Recovered k (C.xy (-a) (-b)) (C.xy c d) ↔ Q (C.xy a b) (C.xy c d) := by
    rw [negative_xy C hk,C.incident]
    grind only
  constructor
  · rintro ⟨z,hr,hz⟩
    obtain ⟨p,q,rfl⟩ := C.exists_xy z
    have he := (reflect_iff _ _).mp ((r.reflect (vec a b) (vec p q)).mpr
      ((negative_reflect C hk _ _).mp hr))
    have hxy : C.xy p q=C.xy (-a) (-b) := congrArg r.send (he.2.trans opp)
    rw [hxy] at hz
    exact test.mp hz
  · intro h
    have hn : vec a b≠zeroVec 2 := by
      intro he
      have ho := (C.incidence _ _).mp h
      unfold orthogonal at ho
      rw [he,overlap_zero] at ho
      exact zero_ne_one (by grind only)
    exact ⟨_,(negative_reflect C hk _ _).mpr ((r.reflect _ _).mp
      ((reflect_iff _ _).mpr ⟨hn,opp.symm⟩)),test.mpr h⟩

end

variable (l : Relabel (@orthogonal 2) Q) {e f : X} (h : Frame Q e f)
variable {k : X → X → X} (hk : Readout Q e f false k)
include l h hk

theorem negative_constant (x : X) : ConstantRow k x ↔ Origin Q x := by
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  exact constant_iff_origin C hk x

theorem negative_axis (x : X) : Axis k x ↔ x=e := by
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  have ho : ConstantRow k (C.axisPoint 0) :=
    (constant_iff_origin C hk _).mpr ((C.origin _).mpr rfl)
  have hu : k (C.axisPoint 0) (C.axisPoint 0)=C.E := by
    rw [ChartMap.axisPoint,entry C hk]
    have hi : (1 : Scalar)⁻¹=1 := NativeCauchyScalarInverse.inverse_one
    rw [show (1+(-0*star 0+ -0*star 0) : Scalar)^3=1 by grind only,hi]
    rfl
  constructor
  · rintro ⟨o,ha,rfl⟩
    rw [(C.origin _).mp ((constant_iff_origin C hk _).mp ha)]
    exact hu
  · rintro rfl
    exact ⟨_,ho,hu⟩

theorem negative_recovery (x y : X) : NegativeIncidence k x y ↔ Q x y := by
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  exact recover_at_chart C hk x y

#print axioms NegativeIncidence
#print axioms negative_recovery
#print axioms negative_axis
end Concise.NativeIncidenceDiagram
