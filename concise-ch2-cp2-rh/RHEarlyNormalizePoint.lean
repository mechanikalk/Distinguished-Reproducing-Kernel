import RHEarlyAction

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
variable {H G A B U V R S N T : X → X → Prop}

/-- Normalize a point by undoing the scale whose norm is its
    diagonal reading. The partner change carries the comparison
    at the unit to the one used in the diagonal test. -/
theorem axis_normalize (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o) (off : ¬ ∀ y, Contact.A Q e y)
    (r : RawRead Q e x x a) (nz : ¬ Origin Q a)
    (jk : am_star Q e o j k) (mul : am_mul Q e o j k a) :
    ∃ H G c, sc_pair Q H G ∧ H c x ∧ Q c c := by
  rcases jk with ⟨jo,_⟩|⟨H,G,h,ej,ke⟩
  · have row := early_single sym loop run zero off mul (show am_mul Q e o j k o from .inl ⟨jo,am_refl⟩)
    exact (nz (fun t hit => zero t ((row t).mp hit))).elim
  have p := early_reflect sym loop run zero off h
  obtain ⟨b,kb⟩ := p.1.1 k
  have ba := early_single sym loop run zero off (am_of p ej kb) mul
  obtain ⟨c,cx⟩ := p.1.2.1 x
  obtain ⟨v,cv⟩ := p.2.1.1 c
  have q := sc_join (rb_shift_back p) (sc_swap sym p)
  obtain ⟨i,ei⟩ := q.1.1 e
  have ib := (q.2.2 ei ⟨k,ke,kb⟩).mp loop
  have ia := (rw_column sym ba).mp ib
  have vx := (r.2.1 _ _ (repeat_paired.mpr q) v i ⟨c,cx,cv⟩ ei).mpr ia
  exact ⟨H,G,c,p,cx,(p.2.2 cx cv).mpr (sym _ _ vx)⟩

#print axioms axis_normalize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
