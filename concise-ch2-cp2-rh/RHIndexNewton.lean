import RHIndexPairs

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X} {Y : ι → ι → X → Prop}

/-- The minor at i,j is computed from the actual four entries. -/
def TwoMinor (Q : X → X → Prop) (e o : X) {ι : Type} (N : ι → ι → X) (i j : ι) :=
  hp_minor Q e o (N i i) (N i j) (N j i) (N j j)

theorem minor_twice (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (axis : ∀ i j, I i → I j → Aligned Q e (N i j))
    (pair : PairFold Q o I H (TwoMinor Q e o N) s) (ss : IntrinsicSum Q s s b) :
    H (fun i => H (TwoMinor Q e o N i)) b := by
  refine pair_fold_double w pin pair ?_ ?_ ss
  · rintro i j z hi hj ⟨a,c,aa,cc,add⟩
    exact ⟨a,c,aq_comm w aa (axis j j hj hj),aq_comm w cc (axis j i hj hi),add⟩
  intro i hi
  obtain ⟨d,p,_⟩ := am_total w (axis i i hi hi) (N i i)
  exact ⟨d,d,p,p,((an_group w).reversible.toProbeSum.zero (ra_origin w) d).2⟩

theorem index_diagonal_square (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (axis : ∀ i j, I i → I j → Aligned Q e (N i j))
    (tr : H (fun i x => x = N i i) t) (sq : am_mul Q e o t t d) :
    H (fun i => H (fun j => am_mul Q e o (N i i) (N j j))) d := by
  refine index_mul w pin sum tr sq ?_
  rintro i a b hi rfl prod
  refine index_mul w pin sum tr (aq_comm w prod (axis i i hi hi)) ?_
  rintro j x y hj rfl mul
  exact mul

/-- The second Newton identity for all finite square matrices.
    If t=tr(N), z=tr(N²) and s is the unordered principal minor sum,
    the trace-square is z+(s+s). This includes the empty packet. -/
theorem index_newton (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (axis : ∀ i j, I i → I j → Aligned Q e (N i j))
    (tr : H (fun i x => x = N i i) t) (sq : am_mul Q e o t t d)
    (power : H (fun i => IndexProduct Q e o H (fun i j x => x = N i j)
      (fun i j x => x = N i j) i i) z)
    (pair : PairFold Q o I H (TwoMinor Q e o N) s) (ss : IntrinsicSum Q s s b) :
    IntrinsicSum Q z b d := by
  obtain ⟨r,zb⟩ := (an_group w).reversible.toProbeSum.total z b
  have both := index_add w pin sum power (minor_twice w pin axis pair ss) zb
  have joined : H (fun i => H (fun j => am_mul Q e o (N i i) (N j j))) r := by
    refine index_map sum both ?_
    rintro i _ hi ⟨a,c,h,g,ac⟩
    unfold IndexProduct at h
    refine index_map sum (index_add w pin sum h g ac) ?_
    rintro j _ hj ⟨x,y,⟨p,k,rfl,rfl,pk⟩,⟨l,m,lm,ij,my⟩,xy⟩
    have ly := (ag_rows w (am_congr w pk ij am_refl am_refl) am_refl am_refl).mp xy
    exact am_move w lm am_refl am_refl ((an_group w).single my ly)
  have direct := index_diagonal_square w pin sum axis tr sq
  have eq : SameRow Q r d := by
    refine index_single w sum ?_ joined direct
    intro i a c hi ha hc
    exact index_single (u':=fun j => am_mul Q e o (N i i) (N j j)) w sum
      (fun _ _ _ _ p q => am_congr w p q am_refl am_refl) ha hc
  exact (ag_rows w am_refl am_refl eq).mp zb

theorem index_newton_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (axis : ∀ i j, I i → I j → Aligned Q e (N i j)) :
    ∃ t z s b d, H (fun i x => x = N i i) t ∧ am_mul Q e o t t d ∧
      H (fun i => IndexProduct Q e o H (fun i j x => x = N i j) (fun i j x => x = N i j) i i) z ∧
      PairFold Q o I H (TwoMinor Q e o N) s ∧ IntrinsicSum Q s s b ∧ IntrinsicSum Q z b d := by
  let T := fun i j x => x = N i j
  have ax : ∀ i j x, I i → I j → T i j x → Aligned Q e x := by
    rintro i j _ hi hj rfl
    exact axis i j hi hj
  have all : ∀ i j, I i → I j → ∃ x, T i j x := fun i j _ _ => ⟨N i j,rfl⟩
  obtain ⟨t,tr⟩ := index_total (u':=fun i => T i i) w sum (fun i hi => all i i hi hi)
  have rt := index_axis w sum (fun i x hi => ax i i x hi hi) tr
  obtain ⟨d,sq,_⟩ := am_total w rt t
  obtain ⟨z,power⟩ := index_total (u':=fun i => IndexProduct Q e o H T T i i) w sum
    (fun i hi => index_product_total w sum ax all all hi hi)
  obtain ⟨s,pair⟩ := pair_fold_total (Y:=TwoMinor Q e o N) w sum
    (fun i j hi hj => hp_minor_total w (axis i i hi hi) (axis i j hi hj) (N j i) (N j j))
  obtain ⟨b,ss⟩ := (an_group w).reversible.toProbeSum.total s s
  exact ⟨t,z,s,b,d,tr,sq,power,pair,ss,index_newton w pin sum axis tr sq power pair ss⟩

#print axioms TwoMinor
#print axioms minor_twice
#print axioms index_diagonal_square
#print axioms index_newton
#print axioms index_newton_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
