import ReturnCubicLineAlgebra
import ReturnCubicLineDiscriminant


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base
open Concise.FieldModel.Ordered

variable {F : Type} [Base F]

theorem cu_norm_one : cu_norm (cu_scalar (Base.one : F)) = Base.one := by
  rw [cu_norm_scalar,mul1,mul1]

theorem cu_norm_next (s : Total F) (h : cb_missing F) (x : F × F × F)
    (p : pos (cu_norm x)) : pos (cu_norm (cu_plus (cu_scalar Base.one) x)) := by
  by_cases z : x = cu_scalar Base.zero
  · rw [z,cu_add_zero,cu_norm_one]
    exact nn_one
  have nz := fun e => z ((cu_norm_zero h x).mp e)
  obtain ⟨a,b,c⟩ := x
  change pos (cu_norm (Base.one+a,Base.zero+b,Base.zero+c))
  rw [zero_add,zero_add,cu_pol_norm]
  rw [cu_pol_norm] at p nz
  exact cu_increase s (cu_discriminant b c) p nz

theorem cu_norm_positive_mul (s : Total F) {x y : F × F × F}
    (p : pos (cu_norm x)) (q : pos (cu_norm y)) : pos (cu_norm (cu_mul x y)) := by
  rw [cu_norm_mul]
  exact s.mul p q

/-- Multiplying by the inverse reduces addition to a unit shift. -/
theorem cu_norm_add (s : Total F) (h : cb_missing F) (x y : F × F × F)
    (p : pos (cu_norm x)) (q : pos (cu_norm y)) : pos (cu_norm (cu_plus x y)) := by
  by_cases z : x = cu_scalar Base.zero
  · rw [z,cu_add_comm,cu_add_zero]
    exact q
  have k := cu_mul_inv h x z
  have r : pos (cu_norm (cu_inv x)) := by
    rcases s.total (cu_norm (cu_inv x)) with u|u
    · exact u
    have bad : pos (-(cu_norm (cu_mul x (cu_inv x)))) := by
      rw [cu_norm_mul, ← mul_neg]
      exact s.mul p u
    rw [k,cu_norm_one] at bad
    exact (one_ne_zero (opposite_zero nn_one bad)).elim
  have hit := cu_norm_positive_mul s p
    (cu_norm_next s h _ (cu_norm_positive_mul s r q))
  rw [cu_mul_add,cu_mul_one,← cu_mul_assoc,k,cu_mul_comm (cu_scalar Base.one),cu_mul_one] at hit
  exact hit

theorem cu_norm_cancel (h : cb_missing F) (x y : F × F × F) (p : pos (cu_norm x))
    (q : pos (cu_norm y)) (eq : cu_plus x y = cu_scalar Base.zero) :
    x = cu_scalar Base.zero := by
  have e : y = cu_neg x :=
    cu_ext (neg_unique (congrArg Prod.fst eq)) (neg_unique (congrArg (fun t => t.2.1) eq))
      (neg_unique (congrArg (fun t => t.2.2) eq))
  rw [e,cu_norm_neg] at q
  exact (cu_norm_zero h x).mp (opposite_zero p q)

@[implicit_reducible]
def cu_base (s : Total F) (h : cb_missing F) : Base (F × F × F) where
  zero := cu_scalar Base.zero
  one := cu_scalar Base.one
  add := cu_plus
  mul := cu_mul
  neg := cu_neg
  inv := cu_inv
  add_assoc := cu_add_assoc
  add_comm := cu_add_comm
  add_zero := cu_add_zero
  add_neg := cu_add_neg
  mul_assoc := cu_mul_assoc
  mul_comm := cu_mul_comm
  mul_one := cu_mul_one
  mul_add := cu_mul_add
  mul_inv := cu_mul_inv h
  inv_zero := cu_inv_zero
  one_ne_zero := cu_one_ne_zero
  dec := inferInstanceAs (DecidableEq (F × F × F))
  pos x := pos (cu_norm x)
  pos_square x := by rw [cu_norm_mul]; exact pos_square _
  pos_add := cu_norm_add s h
  pos_cancel := cu_norm_cancel h

def cu_total (s : Total F) (h : cb_missing F) :
    @Total (F × F × F) (cu_base s h) :=
  letI := cu_base s h
  {
  dec x := s.dec (cu_norm x)
  total x := by
    change pos (cu_norm x) ∨ pos (cu_norm (cu_neg x))
    rw [cu_norm_neg]
    exact s.total _
  mul := fun p q => cu_norm_positive_mul s p q }

#print axioms cu_norm_one
#print axioms cu_norm_next
#print axioms cu_norm_positive_mul
#print axioms cu_norm_add
#print axioms cu_norm_cancel
#print axioms cu_base
#print axioms cu_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
