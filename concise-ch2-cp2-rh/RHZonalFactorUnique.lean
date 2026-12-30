import RHZonalFactors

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

variable {F : X → X → Prop}

theorem zproduct_induct (prod : ZProduct Q e o F j a)
    (H : X → X → Prop) (start : H o e)
    (next : ∀ i k x t y, rc_count Q e o i → IntrinsicSum Q i e k →
      rc_count Q e o t → F i t → am_mul Q e o t x y → ZProduct Q e o F i x → H i x → H k y) :
    H j a :=
  (prod (fun j a => ZProduct Q e o F j a ∧ H j a) ⟨zproduct_empty,start⟩
    (fun i k x t y hi ik ht it tx prev =>
      ⟨zproduct_next prev.1 hi ik ht it tx,next i k x t y hi ik ht it tx prev.1 prev.2⟩)).2

theorem zproduct_cases (prod : ZProduct Q e o F j a) :
    (j = o ∧ a = e) ∨ ∃ i x t, rc_count Q e o i ∧ IntrinsicSum Q i e j ∧
      F i t ∧ am_mul Q e o t x a ∧ ZProduct Q e o F i x :=
  zproduct_induct prod (fun j a => (j = o ∧ a = e) ∨
    ∃ i x t, rc_count Q e o i ∧ IntrinsicSum Q i e j ∧
      F i t ∧ am_mul Q e o t x a ∧ ZProduct Q e o F i x)
    (.inl ⟨rfl,rfl⟩) (fun i _ x t _ hi ij _ it tx prev _ => .inr ⟨i,x,t,hi,ij,it,tx,prev⟩)

/-- Any rule giving one factor row at each position gives one product row. -/
theorem zproduct_single (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (first : ZProduct Q e o F j a) (second : ZProduct Q e o F j b)
    (single : ∀ i x y, F i x → F i y → SameRow Q x y) : SameRow Q a b := by
  refine first (fun j a => ∀ b, ZProduct Q e o F j b → SameRow Q a b) ?_ ?_ b second
  · intro y path
    rcases zproduct_cases path with ⟨_,eq⟩|⟨_,_,_,hi,io,_⟩
    · subst y
      exact am_refl
    exact (roc_live w hi io am_refl).elim
  intro i k x t y hi ik _ it tx ih z path
  rcases zproduct_cases path with ⟨eq,_⟩|⟨h,r,s,_,hk,hs,sr,prev⟩
  · subst k
    exact (roc_live w hi ik am_refl).elim
  have eq := pin (rw_exact pin (am_star_axis w (rc_self w hi))) (rc_injective w hk ik am_refl)
  subst h
  exact am_congr w tx sr (single i t s it hs) (ih r prev)

/-- Compare the independently constructed factorials, falling and
    rising products and signs, then cancel the nonzero denominator. -/
theorem zfactor_single (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hj : rc_count Q e o j) (first : ZFactorFormula Q e o n j a)
    (second : ZFactorFormula Q e o n j b) : SameRow Q a b := by
  obtain ⟨k,_,_,_,_,_,_,_,_,_,jk,neg,sign,fall,rise,fact,next,xy,pr,_,nd,da,st⟩ := first
  obtain ⟨k',_,_,_,_,_,_,_,_,_,jk',neg',sign',fall',rise',fact',next',xy',pr',_,_,db,st'⟩ := second
  have g := an_group w
  have eq := pin (rw_exact pin (am_star_axis w (rc_self w (rc_succ hj jk)))) (g.single jk' jk)
  subst k'
  have pp := zproduct_single w pin fact fact' (fun _ _ _ h h' => g.single h h')
  have rr := zproduct_single w pin next next' (fun _ _ _ h h' => g.single h h')
  have xx := zproduct_single w pin fall fall' (fun _ _ _ h h' => g.cancel h h' am_refl)
  have yy := zproduct_single w pin rise rise' (by
    rintro i _ _ ⟨c,d,nc,cd,id'⟩ ⟨p,q,np,pq,iq⟩
    have dq := g.single ((ag_rows w (g.single nc np) am_refl am_refl).mp cd) pq
    exact g.single ((ag_rows w am_refl dq am_refl).mp id') iq)
  have ss := rpow_congr w sign sign' (an_unique w neg neg') am_refl
  have dd := am_congr w pr pr' pp rr
  have uu := am_congr w st st' ss (am_congr w xy xy' xx yy)
  exact (am_cancel w nd da (am_move w db (am_rev dd) am_refl am_refl)).mpr uu

/-- Within the terminating interval the product formula alone
    recovers the recurrence coefficient, including the empty product. -/
theorem zcoeff_factor_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (label : ZLabel Q e o n l)
    (hj : rc_count Q e o j) (le : Within Q e o j n) :
    ZCoeff Q e o l j a ↔ ZFactorFormula Q e o n j a := by
  refine ⟨fun path => zcoeff_factors w pin hn label path le,?_⟩
  intro formula
  have rl := am_star_axis w (rc_self w (zlabel_count w hn label))
  obtain ⟨b,path⟩ := zcoeff_total w pin rl hj
  have eq := pin (rw_exact pin (zcoeff_axis path))
    (zfactor_single w pin hj formula (zcoeff_factors w pin hn label path le))
  subst a
  exact path

#print axioms zproduct_induct
#print axioms zproduct_cases
#print axioms zproduct_single
#print axioms zfactor_single
#print axioms zcoeff_factor_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
