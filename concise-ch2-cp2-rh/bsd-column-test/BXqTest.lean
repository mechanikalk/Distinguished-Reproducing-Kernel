import BXqDescent
import BXqLarge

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

/-- There is a first negative entry by the indicated exponent.
    The comparisons before it include the unit. -/
def BXqFirst (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (p N : X) : Prop :=
  ∃ k j d x, rc_count Q e o k ∧ IntrinsicSum Q k e j ∧ Within Q e o j N ∧
    rpow_at Q e o p j d ∧ F d x ∧ Smaller Q e o x o ∧ BLjClear Q e o F p k

/-- Once i exceeds L, even the nonnegative term g y can be
    discarded. The positive x would imply i ≤ L. -/
theorem bxq_stop (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (hl : rc_count Q e o l) (li : IntrinsicSum Q l e i)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (hy : rc_count Q e o y)
    (fall : BXqFall Q e o g l i x y) : False := by
  obtain ⟨u,v,_,s,gy,ix,uv,lx,rs⟩ := fall
  have vs := within_trans w ⟨u,count_mul w hg hy gy,an_swap w uv⟩ rs
  have il := be_order w hx nx (rc_succ hl li) hl
    (aq_comm w ix (cd_axis w hx)) (aq_comm w lx (cd_axis w hx)) vs
  exact read_no_back w ⟨e,count_one w,am_one_live w,li⟩ il

/-- A strictly positive gap 4p − a² gives a finite cutoff. Negative
    prime values require only the first step. -/
theorem bxq_first (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h))
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p a)
    (two : IntrinsicSum Q e e n) (four : IntrinsicSum Q n n q)
    (aa : am_mul Q e o a a b) (qp : am_mul Q e o q p t)
    (qb : am_mul Q e o q b l) (li : IntrinsicSum Q l e i) (ij : IntrinsicSum Q i e j)
    (hit : Smaller Q e o a o ∨ Smaller Q e o b t) :
    BXqFirst Q e o (BUCoeff Q e o A B h) p j := by
  have data := bu_data w law
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have hn := rc_succ (count_one w) two
  have hq := count_add w hn hn four
  have hl := count_mul w hq (whole_square w (data.2.1 p a hp.1 hp.2.1 fp) aa) qb
  have hi := rc_succ hl li
  have hj := rc_succ hi ij
  refine (blj_first w data one hp hj).resolve_left ?_
  intro clear
  have ha := clear e p a (rpow_one w (cd_axis w hp.1))
    (be_pos w hj (roc_live w hi ij)) fp
  have gap := hit.resolve_left (blj_conflict w ha)
  obtain ⟨g,hg,qa⟩ := cd_mul w hq ha
  obtain ⟨_,_,x,y,_,_,_,_,_,hx,nx,hy,_,_,fall⟩ := bxq_descent w law hp keep fp ha
    two four aa qp gap qa (am_compose w qa aa qb) hi ij clear
  exact bxq_stop w hg hl li hx nx hy fall

/-- At a retained prime even a negative entry far out on the
    column is detected by the signed prime value alone. -/
theorem bxq_test (w : rw_marked Q e o f M D P)
    (law : BULaw Q e o (BULocal Q e o A B h))
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p a)
    (two : IntrinsicSum Q e e n) (four : IntrinsicSum Q n n q)
    (aa : am_mul Q e o a a b) (qp : am_mul Q e o q p t)
    (qb : am_mul Q e o q b l) (li : IntrinsicSum Q l e i) (ij : IntrinsicSum Q i e j) :
    (BSpRed Q e o (BUCoeff Q e o A B h) p ↔ Smaller Q e o a o ∨ Smaller Q e o b t) ∧
    (BSpRed Q e o (BUCoeff Q e o A B h) p ↔ BXqFirst Q e o (BUCoeff Q e o A B h) p j) := by
  have yes : BSpRed Q e o (BUCoeff Q e o A B h) p → Smaller Q e o a o ∨ Smaller Q e o b t := by
    intro red
    rcases bul_sign w ((bu_data w law).2.1 p a hp.1 hp.2.1 fp) with ha|neg
    · have hn := rc_succ (count_one w) two
      exact .inr ((bds_bound w (.inl (count_mul w (count_add w hn hn four) hp.1 qp))
        (count_mul w ha ha aa)).resolve_right
          (fun large => bxq_large w law hp keep fp ha two four aa qp large red))
    exact .inl neg
  have short := bxq_first w law hp keep fp two four aa qp qb li ij
  have done : BXqFirst Q e o (BUCoeff Q e o A B h) p j →
      BSpRed Q e o (BUCoeff Q e o A B h) p := by
    rintro ⟨_,j,d,x,hk,kj,_,pow,dx,neg,_⟩
    exact ⟨j,d,x,pow,roc_live w hk kj,dx,neg⟩
  exact ⟨⟨yes,fun hit => done (short hit)⟩,fun red => short (yes red),done⟩

#print axioms BXqFirst
#print axioms bxq_stop
#print axioms bxq_first
#print axioms bxq_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
