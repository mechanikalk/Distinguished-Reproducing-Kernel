import BCvPrime
import BXqTest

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The affine scan, its signed complement a, and both column
    tests are readings of the same entry. The endpoint j is 4a²+2. -/
def BXqGrid (Q : X → X → Prop) (e o A B h p : X) : Prop :=
  ∃ m c k a n q b t l i j, am_mul Q e o p p m ∧
    CountRead Q e o (BUHit Q e o A B p) m c k ∧ IntrinsicSum Q c a p ∧
    BUCoeff Q e o A B h p a ∧ IntrinsicSum Q e e n ∧ IntrinsicSum Q n n q ∧
    am_mul Q e o a a b ∧ am_mul Q e o q p t ∧ am_mul Q e o q b l ∧
    IntrinsicSum Q l e i ∧ IntrinsicSum Q i e j ∧
    (BSpRed Q e o (BUCoeff Q e o A B h) p ↔ Smaller Q e o a o ∨ Smaller Q e o b t) ∧
    (BSpRed Q e o (BUCoeff Q e o A B h) p ↔ BXqFirst Q e o (BUCoeff Q e o A B h) p j)

theorem bxq_grid (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h) :
    BXqGrid Q e o A B h p := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have law := bu_law w hA hB hh
  obtain ⟨a,fp⟩ := (bu_data w law).1 p hp.1 hp.2.1
  obtain ⟨ha,m,c,k,pp,scan,ca⟩ := bcv_trace w hA hB hh hp keep fp
  obtain ⟨b,aa,_⟩ := am_total w (am_star_axis w (whole_real w ha)) a
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨n,two⟩ := plus e e
  obtain ⟨q,four⟩ := plus n n
  have hn := rc_succ (count_one w) two
  have hq := count_add w hn hn four
  obtain ⟨t,_,qp⟩ := cd_mul w hq hp.1
  obtain ⟨l,_,qb⟩ := cd_mul w hq (whole_square w ha aa)
  obtain ⟨i,li⟩ := plus l e
  obtain ⟨j,ij⟩ := plus i e
  exact ⟨m,c,k,a,n,q,b,t,l,i,j,pp,scan,ca,fp,two,four,aa,qp,qb,li,ij,
    bxq_test w law hp keep fp two four aa qp qb li ij⟩

/-- Zero is already covered by the strictly positive gap. -/
theorem bxq_zero (w : rw_marked Q e o f M D P)
    (data : BOData Q e o (BUCoeff Q e o A B h)) (hp : CountPrime Q e o p)
    (grid : BXqGrid Q e o A B h p)
    (zero : ∃ x, BUCoeff Q e o A B h p x ∧ SameRow Q x o) :
    BSpRed Q e o (BUCoeff Q e o A B h) p := by
  obtain ⟨_,_,_,a,n,q,b,t,_,_,_,_,_,_,pa,two,four,aa,qp,_,_,_,test,_⟩ := grid
  obtain ⟨x,px,xo⟩ := zero
  have ao := am_trans (data.2.2 p p a x hp.1 hp.2.1 am_refl pa px) xo
  have bo := (am_zero w aa).mpr (.inl ao)
  have hn := rc_succ (count_one w) two
  have nt := ri_two_live w two
  have nq := aq_live w ((ri_double w two).mpr four) nt nt
  exact test.mpr (.inr ⟨t,count_mul w (count_add w hn hn four) hp.1 qp,
    aq_live w qp nq hp.2.1,an_swap w ((rc_add_zero w bo).mpr am_refl)⟩)

#print axioms BXqGrid
#print axioms bxq_grid
#print axioms bxq_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
