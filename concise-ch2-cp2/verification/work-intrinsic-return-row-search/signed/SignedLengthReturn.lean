import SignedDiagonalRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

/-- Choose the turn inside each comparison. No ordered reading,
    orientation, prescribed power or number of cuts is supplied. -/
def hs_from_lengths (Q : X → X → Prop) (e o x y z : X) :=
  ∃ m i j, IntrinsicSum Q e m o ∧ am_mul Q e o i i m ∧ IntrinsicSum Q i j o ∧
    hs_diagonal_read Q e o i j x y z

theorem hs_any_turn (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e m o) (ii : am_mul Q e o i i m) (opp : IntrinsicSum Q i j o) :
    hs_diagonal_read Q e o i j x y z ↔ ac_compact Q e o x y z := by
  obtain ⟨a,_,ia,_⟩ := am_star_total w (ad_axis w ii)
  have ij := am_star_move w ia am_refl (an_unique w (an_skew w en ii ia) opp)
  have unit := an_square_inverse w en ii opp
  have ne : ¬ SameRow Q i j := fun h =>
    am_one_live w ((am_zero w unit).mpr (.inl ((an_fixed w opp).mp h)))
  exact hs_diagonal_read_iff w en ii ij unit ne

theorem hs_lengths_exact (w : rw_marked Q e o f M D P) :
    hs_from_lengths Q e o x y z ↔ ac_compact Q e o x y z := by
  constructor
  · rintro ⟨m,i,j,en,ii,opp,h⟩
    exact (hs_any_turn w en ii opp).mp h
  intro h
  obtain ⟨m,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,_,_,_,_,_,opp,_⟩ := an_quarter w en
  exact ⟨m,i,j,en,ii,opp,(hs_any_turn w en ii opp).mpr h⟩

theorem hs_run_real (w : rw_marked Q e o f M D P)
    (qp : am_star Q e o q p) (qt : IntrinsicSum Q q p t) (qn : am_mul Q e o q p n)
    {I : X → Prop} (run : hs_trace_run Q e o t n I d u v) :
    am_star Q e o u u ∧ am_star Q e o v v := by
  obtain ⟨_,_,_,_,a,b⟩ := hs_run_power w qp qt qn run
  exact ⟨(hs_trace_axis w a).2,(hs_trace_axis w b).2⟩

theorem hs_lengths_real (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) :
    ∃ i j, ¬ SameRow Q i j ∧ IntrinsicSum Q i j o ∧ am_star Q e o i j ∧
      (∀ x y z, hs_diagonal_read Q e o i j x y z ↔ K x y z) ∧
      (∀ x y, ∃ t s n, hs_diagonal_data Q e o i x y t s n) ∧
      (∀ x y t s n, hs_diagonal_data Q e o i x y t s n →
        am_star Q e o t t ∧ am_star Q e o s s ∧ am_star Q e o n n ∧
        (∀ I d u v, hs_trace_run Q e o t n I d u v → am_star Q e o u u ∧ am_star Q e o v v) ∧
        (∀ I d u v, hs_trace_run Q e o s n I d u v → am_star Q e o u u ∧ am_star Q e o v v) ∧
        (∀ a b c u v, hs_pair Q e o true e x e x a → hs_pair Q e o true e y e y b →
          am_mul Q e o a b c →
          (hs_read Q e o true e x e y u v ↔ hs_div Q e o n c v ∧ IntrinsicSum Q u v e))) := by
  obtain ⟨m,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,_,unit,_,ne,ij,opp,_⟩ := an_quarter w en
  refine ⟨i,j,ne,opp,ij,fun x y z => (hs_any_turn w en ii opp).trans (first x y z).symm,
    hs_diagonal_data_total w en ii ij unit,?_⟩
  intro x y t s n data
  obtain ⟨q,h⟩ := hs_total w true am_unit am_unit x y
  obtain ⟨p,_,qp,_⟩ := am_star_total w (hs_axis w h)
  obtain ⟨r,iq,_⟩ := am_total w (ad_axis w ii) q
  obtain ⟨qt,rs,qn⟩ := (hs_diagonal_data_iff w en ii ij unit h qp iq).mp data
  have real := (hs_trace_axis w qt).2
  have turned := (hs_trace_axis w rs).2
  obtain ⟨p',qp',tq⟩ := qt
  obtain ⟨l,rl,sr⟩ := rs
  obtain ⟨a,ja,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) p
  have jp := am_move w ja am_refl am_refl
    (am_star_congr w (ac_star_product w ij qp iq ja) rl am_refl)
  have rn := aq_quad w unit qn iq jp am_one_left
  have qn' := am_move w qn am_refl (am_star_congr w qp qp' am_refl) am_refl
  exact ⟨real,turned,ro_self w (rr_norm w qp qn),
    fun _ _ _ _ => hs_run_real w qp' tq qn',
    fun _ _ _ _ => hs_run_real w rl sr rn,
    fun _ _ _ _ _ => hs_diagonal_measure w en ii ij unit data⟩

theorem hs_lengths_solution (w : rw_marked Q e o f M D P) :
    rax_solution Q e (hs_from_lengths Q e o) (hs_dual (hs_from_lengths Q e o)) := by
  have s : rax_solution Q e (hs_from_lengths Q e o) (ac_partner Q e o) :=
    rax_solution_iff.mpr (au_criterion.mpr
      ⟨o,f,M,D,P,w,fun _ _ _ => hs_lengths_exact w,fun _ _ _ => Iff.rfl⟩)
  exact hs_replace_tables s (fun _ _ _ => Iff.rfl) (hs_group_duality s).1

/-- An equivalence for arbitrary pairs of tables. The geometry is
    retained. Only diagonal measurements enter the first readout. -/
theorem hs_lengths_return :
    rax_solution Q e K L ↔ ∃ o f M D P, rw_marked Q e o f M D P ∧
      (∀ x y z, K x y z ↔ hs_from_lengths Q e o x y z) ∧
      (∀ x y z, L x y z ↔ hs_dual K x y z) := by
  constructor
  · intro sol
    obtain ⟨o,f,M,D,P,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
    exact ⟨o,f,M,D,P,w,fun x y z => (k x y z).trans (hs_lengths_exact w).symm,
      fun x y z => ((hs_group_duality sol).1 x y z).symm⟩
  rintro ⟨o,f,M,D,P,w,k,l⟩
  have s : rax_solution Q e K (ac_partner Q e o) :=
    rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,
      fun x y z => (k x y z).trans (hs_lengths_exact w),fun _ _ _ => Iff.rfl⟩)
  exact hs_replace_tables s (fun _ _ _ => Iff.rfl)
    (fun x y z => (l x y z).trans ((hs_group_duality s).1 x y z))

#print axioms hs_from_lengths
#print axioms hs_any_turn
#print axioms hs_lengths_exact
#print axioms hs_run_real
#print axioms hs_lengths_real
#print axioms hs_lengths_solution
#print axioms hs_lengths_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
