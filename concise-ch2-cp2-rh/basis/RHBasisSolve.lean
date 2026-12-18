import RHBasisReduce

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- Existence and uniqueness of the expansion of every coefficient
    vector. Graphs are compared only where the interval is defined. -/
def BasisSolve (Q : X → X → Prop) (e o : X) (I : X → Prop)
    (H : (X → X → Prop) → X → Prop) :=
  ∀ C, BasisVector Q e o I C → ∃ A, BasisExpansion Q e o I H C A ∧
    ∀ B, BasisExpansion Q e o I H C B → ∀ i, I i → ∀ x, A i x ↔ B i x

theorem basis_extend (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (sum : IndexSum Q o I H)
    (lower : ∀ i, I i → rc_count Q e o i ∧ ¬ Within Q e o n i)
    (fresh : ¬ I n) (vec : BasisVector Q e o (fun i => I i ∨ i = n) C)
    (cy : C n y) (pivot : BasisEntry Q e o n n d) (ad : am_mul Q e o a d y)
    (ra : ZRational Q e o a)
    (rem : BasisExpansion Q e o I H (BasisRemainder Q e o C n a) A) :
    BasisExpansion Q e o (fun i => I i ∨ i = n) (SumNext Q H n) C (BasisExtend I A n a) := by
  have ext := basis_extend_vector fresh rem.1 ra
  refine ⟨ext,?_⟩
  intro j hj x hx
  rcases hj with old|eq
  · obtain ⟨r,hr⟩ := basis_entry_total w pin hn (lower j old).1
    obtain ⟨s,ar,_⟩ := am_total w (ad_axis w ad) r
    obtain ⟨t,st⟩ := (an_group w).reversible.onto s x
    have h := rem.2 j old t ⟨x,r,s,hx,hr,ar,st⟩
    refine ⟨t,s,index_map sum h ?_,⟨a,r,.inr ⟨rfl,rfl⟩,hr,ar⟩,an_swap w st⟩
    rintro i _ hi ⟨b,c,ab,ic,bc⟩
    exact ⟨b,c,.inl ⟨hi,ab⟩,ic,bc⟩
  subst j
  have xy := (vec n (.inr rfl)).2.2 x y hx cy
  subst x
  exact ⟨o,y,basis_lower_zero w pin hn sum lower (A:=BasisExtend I A n a)
    (fun i hi => ext i (.inl hi)),⟨a,d,.inr ⟨rfl,rfl⟩,pivot,ad⟩,
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) y).1⟩

theorem basis_solve_step (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (sum : IndexSum Q o I H)
    (lower : ∀ i, I i → rc_count Q e o i ∧ ¬ Within Q e o n i)
    (fresh : ¬ I n) (prev : BasisSolve Q e o I H) :
    BasisSolve Q e o (fun i => I i ∨ i = n) (SumNext Q H n) := by
  intro C vec
  obtain ⟨⟨y,cy⟩,rat,_⟩ := vec n (.inr rfl)
  obtain ⟨d,pivot⟩ := basis_entry_total w pin hn hn
  have nd := basis_pivot w pin hn pivot
  have qd := basis_entry_rational w hn pivot
  have rd := zr_axis w qd
  obtain ⟨a,ad⟩ := ap_divide w rd (zr_axis w (rat y cy)) nd
  have ra := basis_sum_div w qd nd (rat y cy) (aq_comm w ad rd)
  have res := basis_remainder w pin hn (I:=I) (C:=C) (fun i hi => (lower i hi).1)
    (fun i hi => vec i (.inl hi)) ra
  obtain ⟨A,exp,only⟩ := prev _ res
  refine ⟨_,basis_extend w pin hn sum lower fresh vec cy pivot ad ra exp,?_⟩
  intro B second i hi x
  obtain ⟨ba,back⟩ := basis_reduce w pin hn sum lower vec second cy pivot ad
  rcases hi with old|eq
  · exact (basis_extend_entry fresh old).trans (only B back i old x)
  subst i
  constructor
  · intro top
    have eq := (top.resolve_left (fun h => fresh h.1)).2
    subst x
    exact ba
  intro bx
  exact .inr ⟨rfl,(second.1 n (.inr rfl)).2.2 x a bx ba⟩

#print axioms BasisSolve
#print axioms basis_extend
#print axioms basis_solve_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
