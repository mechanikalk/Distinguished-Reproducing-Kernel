import ReturnCubicLineCone


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base
open Concise.FieldModel.Ordered

variable {F : Type} [Base F]

/-- Above 1 + u² + v² the depressed cubic is nonnegative. -/
theorem cu_above (s : Total F) (r u v : F)
    (p : pos (r + -(Base.one + u*u + v*v))) :
    pos (u + (r*r*r + v*r)) := by
  have m : pos (r + -Base.one) := by
    rw [show r + -Base.one = (r + -(Base.one + u*u + v*v)) + (u*u + v*v) by bring_nf]
    exact pos_add _ _ p (pos_add _ _ (pos_square _) (pos_square _))
  have rr : pos r := by
    rw [show r = (r + -Base.one) + Base.one by bring_nf]
    exact pos_add _ _ m nn_one
  let t := u + (r*r + v*r)
  have sum : pos (t+t) := by
    rw [show t+t = (r+v)*(r+v) + r*(r + -Base.one) +
        (r + -(Base.one + u*u + v*v)) + (u+Base.one)*(u+Base.one) by unfold t; bring_nf]
    exact pos_add _ _ (pos_add _ _ (pos_add _ _ (pos_square _) (s.mul rr m)) p)
      (pos_square _)
  have ht : pos t := by
    rcases s.total t with q|q
    · exact q
    rw [show t = (t+t) + -t by bring_nf]
    exact pos_add _ _ sum q
  rw [show u + (r*r*r + v*r) = t + (r*r)*(r + -Base.one) by unfold t; bring_nf]
  exact pos_add _ _ ht (s.mul (pos_square _) m)

theorem cu_numeral (s : Total F) (h : cb_missing F) (n : Nat) :
    @numeral (F × F × F) (cu_base s h) n = cu_scalar (numeral F n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cu_plus (@numeral _ (cu_base s h) n) (cu_scalar Base.one) =
      cu_scalar (numeral F n + Base.one)
    rw [ih]
    exact cu_ext rfl (add0 _) (add0 _)

theorem cu_bounded (s : Total F) (h : cb_missing F) (bnd : Bounded F) :
    @Bounded (F × F × F) (cu_base s h) := by
  rintro ⟨a,b,c⟩
  let d := (-b)*(-c)+(-b)*(-c)
  let u := ((-b)*(-b)*(-b) + (-b)*(-b)*(-b)) +
    (((-c)*(-c)*(-c) + (-c)*(-c)*(-c)) + ((-c)*(-c)*(-c) + (-c)*(-c)*(-c)))
  let v := -(d+d+d)
  obtain ⟨n,hn⟩ := bnd (a+(Base.one+u*u+v*v))
  refine ⟨n,?_⟩
  rw [cu_numeral]
  change pos (cu_norm (numeral F n + -a,Base.zero + -b,Base.zero + -c))
  rw [zero_add,zero_add,cu_pol_norm]
  let r := numeral F n + -a
  change pos (u + cu_pol d r)
  rw [show cu_pol d r = r*r*r + v*r by unfold v cu_pol; bring_nf]
  apply cu_above s
  rw [show r + -(Base.one+u*u+v*v) = numeral F n + -(a+(Base.one+u*u+v*v)) by
    unfold r; bring_nf]
  exact hn

#print axioms cu_above
#print axioms cu_numeral
#print axioms cu_bounded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
