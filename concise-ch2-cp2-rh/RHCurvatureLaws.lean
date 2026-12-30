import RHRicciColumns

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

def CurvatureLaws (Q : X → X → Prop) (e o f : X) :=
  ∃ a b c, IntrinsicSum Q e e a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q b b c ∧
    (∀ x, PositiveChart Q e o true x ∧ (PositiveChart Q e o false x ↔ rball Q e o x)) ∧
    (∀ sign other x y u v s t, ScalarTensor Q e o f sign x y s →
      ScalarTensor Q e o f other u v t → (SameRow Q s t ↔ sign = other)) ∧
    (∀ sign k, ((∃ s, RicciTensor Q e o f sign o o e e s ∧ hs_sign Q o sign k s) ↔ k = b) ∧
      ((∃ s, RicciTensor Q e o f sign o o e e s ∧ hs_sign Q o sign k s) ↔
       ∃ s, AreaCompact Q e o f e e s ∧ WeightAt Q e o (fun i j => hs_pair Q e o true e i e j) k e e s)) ∧
    (∀ sign x u v i j k s, TangentPair Q e o sign x x u u i → TangentPair Q e o sign x x v v j →
      TangentPair Q e o sign x x v u k →
      (CurvatureTensor Q e o sign x x u u v v s ↔ ∃ m n t, am_mul Q e o i j m ∧
        NormAt Q e o k n ∧ IntrinsicSum Q m n t ∧ hs_sign Q o sign t s)) ∧
    (∀ sign x d u i k s, hs_pair Q e o sign e x e x d → ro_positive Q e o d →
      ¬ SameRow Q u o → TangentPair Q e o sign x x u u i → am_mul Q e o i i k →
      ¬ SameRow Q k o ∧ (CurvatureTensor Q e o sign x x u u u u s ↔
        ∃ t, hs_sign Q o sign a t ∧ am_mul Q e o t k s)) ∧
    ∀ sign x y,
      (∀ p u, RicciBack Q e o f sign x y p u ↔ ChartBack Q e o sign x y p u) ∧
      (∀ u j v l s, CurvatureTensor Q e o sign x y u j v l s ↔ SpaceValue Q e o sign x y u j v l s) ∧
      (∀ u j m n, TangentPair Q e o sign x y u j m → TangentPair Q e o sign y x j u n →
        am_star Q e o m n) ∧
      (∀ u j i k t s, TangentPair Q e o sign x y u j i → IntrinsicSum Q i i k →
        IntrinsicSum Q k i t → (RicciTensor Q e o f sign x y u j s ↔ hs_sign Q o sign t s)) ∧
      ((∃ s, ScalarTensor Q e o f sign x y s) ↔ ¬ hs_pair Q e o sign e x e y o) ∧
      ∀ d, hs_pair Q e o sign e x e y d → ¬ SameRow Q d o →
        (∀ s, ScalarTensor Q e o f sign x y s ↔ hs_sign Q o sign c s) ∧
        ∀ u j v l, ∃ s, CurvatureTensor Q e o sign x y u j v l s ∧
          ∀ t, CurvatureTensor Q e o sign x y u j v l t → s = t

theorem tensor_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : CurvatureTensor Q e o sign x y u j v l s) (g : CurvatureTensor Q e o sign x y u j v l t) :
    s = t := by
  obtain ⟨r,rh,p,hp,ps⟩ := h
  obtain ⟨z,zg,q,gq,qt⟩ := g
  have rz := curvature_unique w rh zg
  obtain ⟨live,d,i,base,tilt,di⟩ := (response_iff w).mp hp
  have gp : ChartMetric Q e o sign x y z p :=
    ⟨live,d,i,base,tilt,am_move w di am_refl am_refl rz⟩
  have pq := metric_unique w gp ((response_iff w).mp gq)
  exact pin (rw_exact pin qt.1) (ap_unique w (ap_compat w ps pq am_refl am_refl) qt)

theorem curvature_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    CurvatureLaws Q e o f := by
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,two⟩ := total e e
  obtain ⟨b,three⟩ := total a e
  obtain ⟨c,six⟩ := total b b
  refine ⟨a,b,c,two,three,six,chart_faces w,fun _ _ _ _ _ _ _ _ => scalar_face w,
    fun sign k => ⟨ricci_weight w pin two three sign k,curvature_weight w pin sign k⟩,
    fun _ _ _ _ _ _ _ _ => tensor_bisection w,
    fun _ _ _ _ _ _ _ base pd nu hu sq => tensor_section w base pd nu hu sq two,?_⟩
  intro sign x y
  refine ⟨fun _ _ => ricci_back w,fun _ _ _ _ _ => curvature_tensor w,
    fun _ _ _ _ => tangent_adjoint w,fun _ _ _ _ _ _ => ricci_tensor w,scalar_regular w,?_⟩
  intro d base nd
  refine ⟨fun _ => scalar_tensor w base nd two three six,?_⟩
  intro u j v l
  obtain ⟨s,h⟩ := tensor_total w base nd u j v l
  exact ⟨s,h,fun _ => tensor_unique w pin h⟩

#print axioms CurvatureLaws
#print axioms tensor_unique
#print axioms curvature_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
