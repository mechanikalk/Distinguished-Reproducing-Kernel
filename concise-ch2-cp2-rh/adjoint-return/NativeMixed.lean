import RHPolarSelection
import RHAdjoint
import RHContactScale
import RHUnits

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q : X → X → Prop}

/-- The multiplier p = 1 + i has squared norm 2. The mixed action of p and d
    preserves every entry of all three tables. At the unit, the reciprocal
    returns the original row, the adjoint misses it, and neither diagonal
    reading is shared. The adjoint also misses every other nonzero row. -/
def NativeMixed (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  ∃ i p n d m r y z t, Turn Q e o i ∧
    IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
    NormAt Q e o p n ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q p o ∧
    am_star Q e o p m ∧ am_star Q e o d r ∧ am_mul Q e o p r e ∧ ¬ SameRow Q d p ∧
    am_mul Q e o p e y ∧ am_mul Q e o m y z ∧ am_mul Q e o r y t ∧
    SameRow Q t e ∧ ¬ SameRow Q z t ∧ ¬ SameRow Q z e ∧
    ¬ ((∃ b, K e e b ∧ K y y b) ∨ (∃ b, L e e b ∧ L y y b)) ∧
    (∀ x u a, ¬ SameRow Q x o → am_mul Q e o p x u → am_mul Q e o m u a → ¬ SameRow Q a x) ∧
    (∀ x, ∃ u, am_mul Q e o p x u) ∧ (∀ v, ∃ a, am_mul Q e o d v a) ∧
    ∀ x v u a, am_mul Q e o p x u → am_mul Q e o d v a →
      (Q x v ↔ Q u a) ∧ (∀ b, K x v b ↔ K u a b) ∧ ∀ b, L x v b ↔ L u a b

theorem native_mixed_pair {e : X} {K L : X → X → X → Prop} (sol : rax_solution Q e K L) :
    ∃ o, Origin Q o ∧ NativeMixed Q e o K L := by
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨p,n,ei,two,pn,atom⟩ := first_atom w hi
  have rp := gaussian_axis w atom.1
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ne : ¬ SameRow Q n e := fun h => am_one_live w (rc_injective w two (zero e).1 h)
  obtain ⟨d,m,r,y,z,t,pm,dr,pr,ey,yz,yt,te,close,_,diag⟩ :=
    packet w k' l' rp atom.2.1 (am_one_live w)
  have fail : ¬ SameRow Q z t := fun h => ne (norm_unique w pn ⟨m,pm,close.mp h⟩)
  have diff : ¬ SameRow Q d p :=
    fun h => ne (norm_unique w pn ⟨r,am_star_move w dr h am_refl,pr⟩)
  refine ⟨o,ra_origin w,i,p,n,d,m,r,y,z,t,hi,ei,two,pn,ne,atom.2.1,pm,dr,pr,diff,ey,yz,yt,
    te,fail,fun h => fail (am_trans h (am_rev te)),fun h => fail (diag.mpr h),?_,?_,?_,?_⟩
  · intro x u a nx xu ua h
    exact ne (norm_unique w pn ⟨m,pm,(adjoint_loop_iff w nx pm xu ua).mp h⟩)
  · intro x
    obtain ⟨u,xu,_⟩ := am_total w rp x
    exact ⟨u,xu⟩
  · intro v
    obtain ⟨a,va,_⟩ := am_total w (am_star_axis w dr) v
    exact ⟨a,va⟩
  intro x v u a xu va
  exact contact_tables w k' l' dr (am_reverse w pr) xu va

/-- Every table with the two original return laws has this example at every mark. -/
theorem native_mixed (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L,
      Origin Q o ∧ rax_solution Q e K L ∧ NativeMixed Q e o K L ∧
      hs_member K L (NativeMixed Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,origin,out⟩ := native_mixed_pair sol
  exact ⟨o,_,_,origin,sol,out,(hs_member_rule sol _).mp out⟩

/-- The original closed model realizes this distinction. -/
theorem native_mixed_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ NativeMixed Q e o K L ∧
      hs_member K L (NativeMixed Q e o K L) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,h⟩ := (native_mixed (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,h⟩

#print axioms NativeMixed
#print axioms native_mixed_pair
#print axioms native_mixed
#print axioms native_mixed_model

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
