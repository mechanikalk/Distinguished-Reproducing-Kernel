import RRContact
import RRWeights

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {W : X → X → X → Prop} {T U : X → X → Prop}

/-- Read only the ordered outputs of a graph. The index n, the
    reciprocal and the target relation of the return do not enter. -/
def RRStepView (Q : X → X → Prop) (e o : X)
    (W : X → X → X → Prop) (T : X → X → Prop) : Prop :=
  ∀ k j i t x, rc_count Q e o k → rc_count Q e o j → IntrinsicSum Q k e i →
    W k j t → W i j x → ∀ a, T t a ↔ Q x a

/-- For n x = t the input return transports every test from t to x.
    No restriction on the column, no power formula and no division. -/
theorem rr_transport (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (u : SameViews Q U) (read : RRReads Q e n U) (s : SameViews Q T)
    (nx : am_mul Q e o n x t) :
    ∀ a, T t a ↔ ReadThrough Q U (ReadThrough Q T U) x a := by
  obtain ⟨⟨_,bare,ret⟩,_⟩ := polar_local (polar_recover sol ee)
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have pair := repeat_paired.mp (views_paired sym u)
  obtain ⟨b,eb⟩ := pair.1.1 e
  have bb := (rr_sign_square w sol ee u eb).mp read
  obtain ⟨z,xz⟩ := pair.1.1 x
  obtain ⟨d,zd⟩ := pair.1.1 z
  have nd := am_compose w bb (am_of pair eb xz) (am_of pair eb zd)
  have dt := am_congr w nd nx am_refl am_refl
  have zt : ∀ a, U z a ↔ Q t a := fun a => (zd a).trans (dt a)
  intro a
  exact ((views_through (views_product sym s u) xz).trans
    ((overlap_commute live bare s u z a).trans (views_through s zt))).symm

/-- A single shared positive entry already suffices. No comparison
    over a prescribed family of columns is necessary. -/
theorem rr_one_entry (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (u : SameViews Q U) (read : RRReads Q e n U) (s : SameViews Q T)
    (nx : am_mul Q e o n x t) :
    (∃ a, T t a ∧ Q x a) ↔ (∃ a, Q x a) ∧ RRNeutral Q U T := by
  obtain ⟨⟨_,bare,ret⟩,_⟩ := polar_local (polar_recover sol ee)
  have sym := bare_symmetric bare
  have r := views_product sym u (views_product sym s u)
  have step := rr_transport w sol ee u read s nx
  constructor
  · rintro ⟨a,ta,xa⟩
    exact ⟨⟨a,xa⟩,pencil_cell_unique bare ret r (views_self Q) ((step a).mp ta) xa⟩
  · rintro ⟨⟨a,xa⟩,back⟩
    exact ⟨a,(step a).mpr ((back x a).mpr xa),xa⟩

/-- A single transition detects the entire original relation, except
    when the child is blank. In that case every admissible view works. -/
theorem rr_transition (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (u : SameViews Q U) (read : RRReads Q e n U) (s : SameViews Q T)
    (nx : am_mul Q e o n x t) :
    (∀ a, T t a ↔ Q x a) ↔ Origin Q x ∨ RRNeutral Q U T := by
  obtain ⟨⟨_,bare,_⟩,rows⟩ := polar_local (polar_recover sol ee)
  have sym := bare_symmetric bare
  have r := views_product sym u (views_product sym s u)
  have step := rr_transport w sol ee u read s nx
  constructor
  · intro act
    rcases rows x with ⟨a,hit⟩ | blank
    · exact .inr (((rr_one_entry w sol ee u read s nx).mp ⟨a,(act a).mpr hit,hit⟩).2)
    exact .inl (fun a yes => blank ⟨a,yes⟩)
  · rintro (blank | back)
    · have pair := repeat_paired.mp (views_paired sym r)
      obtain ⟨y,xy⟩ := pair.1.1 x
      have empty := (sc_origin pair xy).mp blank
      exact fun a => (step a).trans ((xy a).trans
        ⟨fun h => (empty a h).elim,fun h => (blank a h).elim⟩)
    exact fun a => (step a).trans (back x a)

/-- Only the successive terms and the arithmetic identity n x = t
    occur in this condition. A live child ensures a nonvacuous test. -/
def RRDivision (Q : X → X → Prop) (e o n : X) (W : X → X → X → Prop) : Prop :=
  (∃ k j i t x, rc_count Q e o k ∧ rc_count Q e o j ∧ IntrinsicSum Q k e i ∧
    W k j t ∧ W i j x ∧ ¬ Origin Q x) ∧
  ∀ k j i t x, rc_count Q e o k → rc_count Q e o j → IntrinsicSum Q k e i →
    W k j t → W i j x → am_mul Q e o n x t

/-- Identifying the first successor by its actual output rows is
    equivalent to selecting the unique test that returns Q. -/
theorem rr_step_view_iff (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (steps : RRDivision Q e o n W)
    (u : SameViews Q U) (read : RRReads Q e n U) (s : SameViews Q T) :
    RRStepView Q e o W T ↔ RRNeutral Q U T := by
  constructor
  · intro act
    obtain ⟨k,j,i,t,x,ck,cj,ki,wt,wx,live⟩ := steps.1
    have nx := steps.2 k j i t x ck cj ki wt wx
    exact ((rr_transition w sol ee u read s nx).mp (act k j i t x ck cj ki wt wx)).resolve_left live
  · intro back k j i t x ck cj ki wt wx
    have nx := steps.2 k j i t x ck cj ki wt wx
    exact (rr_transition w sol ee u read s nx).mpr (.inr back)

/-- The index identity follows also from the predecessor comparison
    and conservation alone, before the base weight is determined. -/
theorem rr_index_product (w : rw_marked Q e o f M D P)
    (prev : IntrinsicSum Q p e n) (sum : IntrinsicSum Q x y t)
    (py : am_mul Q e o p x y) : am_mul Q e o n x t := by
  have rn := an_sum_axis w (ad_axis w py) am_unit prev
  obtain ⟨z,nx,_⟩ := am_total w rn x
  have g := an_group w
  exact am_move w nx am_refl am_refl
    (g.single (ad_right w g prev py am_one_left nx) (an_swap w sum))

/-- Supply the division identity and a live transition for every
    split graph with nonblank base. No proposed view occurs here. -/
theorem rr_split_division (w : rw_marked Q e o f M D P)
    (nu : am_mul Q e o n u e) (ru : Aligned Q e u) (live : ¬ Origin Q h)
    (split : RRSplit Q e o u b h W) : RRDivision Q e o n W := by
  have step : ∀ k j i t x, rc_count Q e o k → rc_count Q e o j → IntrinsicSum Q k e i →
      W k j t → W i j x → am_mul Q e o n x t := by
    intro k j i t x ck cj ki wt wx
    have ux := ((split.2 k j t ck cj wt).1 i x ki).mp wx
    exact rr_factor w nu ux am_one_left
  have wh := (split.1 o o h am_refl am_refl).mpr am_refl
  have zero : rc_count Q e o o := rc_null am_refl
  obtain ⟨i,oi⟩ := (an_group w).reversible.toProbeSum.total o e
  have first := (split.2 o o h zero zero wh).1
  obtain ⟨x,ux,_⟩ := am_total w ru h
  have wx := (first i x oi).mpr ux
  have nx := step o o i h x zero zero oi wh wx
  exact ⟨⟨o,o,i,h,x,zero,zero,oi,wh,wx,fun blank =>
    live ((am_is_zero w).mpr ((am_zero w nx).mpr (.inr ((am_is_zero w).mp blank))))⟩,step⟩

#print axioms RRStepView
#print axioms rr_transport
#print axioms rr_one_entry
#print axioms rr_transition
#print axioms RRDivision
#print axioms rr_step_view_iff
#print axioms rr_index_product
#print axioms rr_split_division

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
