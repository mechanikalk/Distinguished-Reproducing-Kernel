import RHBasisSolve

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

theorem basis_move (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (s : IndexSum Q o I H) (t : IndexSum Q o J G) (eq : ∀ i, I i ↔ J i)
    (exp : BasisExpansion Q e o I H C A) : BasisExpansion Q e o J G C A := by
  refine ⟨fun i hi => exp.1 i ((eq i).mpr hi),?_⟩
  intro j hj x cx
  exact basis_sum_same w pin s t eq (exp.2 j ((eq j).mpr hj) x cx)

theorem basis_reorder (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (s : IndexSum Q o I H) (t : IndexSum Q o J G) (eq : ∀ i, I i ↔ J i)
    (solve : BasisSolve Q e o I H) : BasisSolve Q e o J G := by
  intro C vec
  obtain ⟨A,exp,one⟩ := solve C (fun i hi => vec i ((eq i).mp hi))
  exact ⟨A,basis_move w pin s t eq exp,fun B alt i hi =>
    one B (basis_move w pin t s (fun j => (eq j).symm) alt) i ((eq i).mpr hi)⟩

theorem basis_first (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (seg : BandSegment Q e o o m I H) : BasisSolve Q e o I H := by
  have empty : BasisSolve Q e o (fun _ => False) (fun _ z => z = o) :=
    fun C c => ⟨C,⟨c,fun _ h => h.elim⟩,fun _ _ _ h => h.elim⟩
  have h := basis_solve_step w pin (n:=o) (rc_null am_refl) index_empty
    (fun _ h => h.elim) (fun h => h) empty
  refine basis_reorder w pin (index_next index_empty (α:=o) (fun h => h)) seg.1 ?_ h
  intro i
  apply Iff.trans _ (seg.2.1 i).symm
  constructor
  · rintro (bad|eq)
    · exact bad.elim
    subst i
    exact ⟨rc_null am_refl,o,rc_null am_refl,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).2⟩
  rintro ⟨hi,d,hd,id'⟩
  exact .inr (pin (rw_exact pin (am_null w))
    (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w hd) id').1)

theorem basis_interval (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ha : rc_count Q e o a) (ab : IntrinsicSum Q a e b)
    (old : BandSegment Q e o a b I H) (seg : BandSegment Q e o b m J G) :
    (∀ i, I i → rc_count Q e o i ∧ ¬ Within Q e o b i) ∧ ¬ I b ∧
      ∀ i, (I i ∨ i = b) ↔ J i := by
  have hb := rc_succ ha ab
  have lower : ∀ i, I i → rc_count Q e o i ∧ ¬ Within Q e o b i := by
    intro i hi
    obtain ⟨ci,ia⟩ := (old.2.1 i).mp hi
    exact ⟨ci,fun bi => ((within_succ_iff w pin ha ha ab).mp (within_trans w bi ia)).2 rfl⟩
  have bb : Within Q e o b b :=
    ⟨o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) b).2⟩
  refine ⟨lower,fun h => (lower b h).2 bb,?_⟩
  intro i
  apply Iff.trans _ (seg.2.1 i).symm
  constructor
  · rintro (hi|eq)
    · obtain ⟨ci,ia⟩ := (old.2.1 i).mp hi
      exact ⟨ci,within_trans w ia ⟨e,count_one w,ab⟩⟩
    subst i
    exact ⟨hb,bb⟩
  rintro ⟨hi,d,hd,id'⟩
  rcases rc_cases hd with zero|⟨c,hc,cd⟩
  · exact .inr (pin (rw_exact pin (am_star_axis w (rc_self w hb))) ((rc_add_zero w zero).mp id'))
  obtain ⟨r,ic⟩ := (an_group w).reversible.toProbeSum.total i c
  have ra := rc_injective w ((rc_add_step w cd ic).mp id') ab am_refl
  exact .inl ((old.2.1 i).mpr ⟨hi,c,hc,(ag_rows w am_refl am_refl ra).mp ic⟩)

/-- The triangular algorithm works in every enumeration of the
    recovered count interval, including the constant band alone. -/
theorem basis_solve (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (seg : BandSegment Q e o n m I H) : BasisSolve Q e o I H := by
  refine rc_induct hn (fun n => ∀ m I H, BandSegment Q e o n m I H → BasisSolve Q e o I H)
    ?_ ?_ m I H seg
  · intro k ko m I H h
    have eq := pin (rw_exact pin (am_null w)) ko
    subst k
    exact basis_first w pin h
  intro a b ha ih ab m J G g
  obtain ⟨S,F,h⟩ := band_segment w pin ha ab
  obtain ⟨low,fresh,eq⟩ := basis_interval w pin ha ab h g
  exact basis_reorder w pin (index_next h.1 fresh) g.1 eq
    (basis_solve_step w pin (rc_succ ha ab) h.1 low fresh (ih b S F h))

#print axioms basis_move
#print axioms basis_reorder
#print axioms basis_first
#print axioms basis_interval
#print axioms basis_solve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
