import OrderedPhase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw PolarCode
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

variable {A B : polar_code_carrier (Links K) e}

/-- Relative to a nonzero skew axis A, every skew B is obtained by
    a unique fixed scalar. The scalar is the explicit code A⁻¹ B.
    The result includes B equal to zero. -/
theorem ordered_skew_ratio (r : ReturnsAt K e f o)
    (sa : polar_code_eq (polar_code_star r.spine A) (polar_code_neg r.spine A))
    (nz : ¬ polar_code_eq A (polar_code_zero r.spine))
    (sb : polar_code_eq (polar_code_star r.spine B) (polar_code_neg r.spine B)) :
    let p := r.spine
    let D := polar_code_mul p (polar_code_inv p A) B
    polar_code_eq (polar_code_star p D) D ∧
    polar_code_eq (polar_code_mul p A D) B ∧
    ∀ C, polar_code_eq (polar_code_mul p A C) B ↔ polar_code_eq C D := by
  intro p D
  have ab : Abelian (Links K) e f := (Release.geometry r).2.2.1
  obtain ⟨x,_,ax,_⟩ := A.property
  obtain ⟨y,_,byy,_⟩ := B.property
  have nx : x≠o := fun eq => nz ((polar_code_iff ax (polar_code_zero_read p)).mpr eq)
  have live : ¬ Origin (Links K) x := fun h => nx (p.pin h)
  obtain ⟨_,ja,na⟩ := sa
  obtain ⟨_,jb,nb⟩ := sb
  obtain ⟨w,fix,xw⟩ := RankTest.skew_division p ab
    ((polar_code_star_read p ax).mp ja) ((polar_code_neg_read p ax).mp na) live
    ((polar_code_star_read p byy).mp jb) ((polar_code_neg_read p byy).mp nb)
  obtain ⟨_,_,ai,_⟩ := (polar_code_inv p A).property
  obtain ⟨z,_,dz,_⟩ := D.property
  have ix := (polar_code_inv_read p ax nx).mp ai
  have iy := (polar_code_mul_read p ai byy).mp dz
  have wz : w=z := p.mul_assoc ix xw (p.unit_left fix.1) iy
  have dw : D.val w := wz.symm ▸ dz
  refine ⟨⟨_,(polar_code_star_read p dw).mpr fix,dw⟩,
    ⟨_,(polar_code_mul_read p ax dw).mpr xw,byy⟩,?_⟩
  intro C
  obtain ⟨_,_,cc,_⟩ := C.property
  constructor
  · intro eq
    have xc := (polar_code_mul_read p ax cc).mp ((polar_code_ext.mp eq y).mpr byy)
    exact (polar_code_iff cc dw).mpr (p.cancel_right live (ab xc) (ab xw))
  intro eq
  exact ⟨_,(polar_code_mul_read p ax ((polar_code_ext.mp eq w).mpr dw)).mpr xw,byy⟩

#print axioms ordered_skew_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
