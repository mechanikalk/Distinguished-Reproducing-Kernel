import RHScaleConverse
import RHFluxMatrix

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b i r u h v g z : X}
variable {S : X → Prop} {K L : X → X → X → Prop}

/-- Four applications return the initial pair, with no earlier return. -/
def OrbitFour (Q : X → X → Prop) (e o r u h v g a b : X) : Prop :=
  ∃ i j k l m n, ScaledPair Q e o r u h v g a b i j ∧
    ScaledPair Q e o r u h v g i j k l ∧ ScaledPair Q e o r u h v g k l m n ∧
    ScaledPair Q e o r u h v g m n a b ∧
    (¬ (i = a ∧ j = b)) ∧ (¬ (k = a ∧ l = b)) ∧ ¬ (m = a ∧ n = b)

/-- Negation has no nonzero fixed pair. Determinism then rules out
    returns after one or three applications as well. -/
theorem scaled_four (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (rr : Aligned Q e r) (law : SquareMinusOne Q e o r u h v g)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (live : ¬ (SameRow Q a o ∧ SameRow Q b o)) :
    OrbitFour Q e o r u h v g a b := by
  obtain ⟨i,j,one⟩ := scaled_total w rr ra rb u h v g
  obtain ⟨ri,rj⟩ := scaled_axes w ru rh rv rg one
  obtain ⟨k,l,two⟩ := scaled_total w rr ri rj u h v g
  obtain ⟨rk,rl⟩ := scaled_axes w ru rh rv rg two
  obtain ⟨m,n,three⟩ := scaled_total w rr rk rl u h v g
  obtain ⟨rm,rn⟩ := scaled_axes w ru rh rv rg three
  obtain ⟨p,q,four⟩ := scaled_total w rr rm rn u h v g
  obtain ⟨ak,bl⟩ := law _ _ _ _ _ _ one two
  obtain ⟨kp,lq⟩ := law _ _ _ _ _ _ three four
  have pa : p = a := pin (rw_exact pin ra) (an_unique w kp (an_swap w ak))
  have qb : q = b := pin (rw_exact pin rb) (an_unique w lq (an_swap w bl))
  subst p q
  have noTwo : ¬ (k = a ∧ l = b) := by
    rintro ⟨ka,lb⟩
    subst k l
    exact live ⟨(an_fixed w ak).mp am_refl,(an_fixed w bl).mp am_refl⟩
  have noOne : ¬ (i = a ∧ j = b) := by
    rintro ⟨ia,jb⟩
    subst i j
    exact noTwo (scaled_single w pin ru rh rv rg two one)
  refine ⟨i,j,k,l,m,n,one,two,three,four,noOne,noTwo,?_⟩
  rintro ⟨ma,nb⟩
  subst m n
  exact noOne (scaled_single w pin ru rh rv rg one four)

/-- The flux matrix has determinant d. Its unique positive scale turns
    zero trace into a square of minus the identity and conversely. -/
def QuarterLaw (Q : X → X → Prop) (e o u h v g d : X) : Prop :=
  ∃ x y r m, IntrinsicSum Q x v u ∧ IntrinsicSum Q y g h ∧ Area Q e o x y v g d ∧
    ro_positive Q e o r ∧ am_mul Q e o r r m ∧ am_mul Q e o m d e ∧
    (∀ a b, ro_positive Q e o a → am_mul Q e o a a b → am_mul Q e o b d e → a = r) ∧
    (∀ t, IntrinsicSum Q d t o → (Diagonal Q u v g o ↔
      ∀ a b i j p q, MatrixPair Q e o x y v g a b i j →
        am_mul Q e o t a p → am_mul Q e o t b q → MatrixPair Q e o x y v g i j p q)) ∧
    (Diagonal Q u v g o ↔ SquareMinusOne Q e o r x y v g) ∧
    (Diagonal Q u v g o → ∀ a b, Aligned Q e a → Aligned Q e b →
      (¬ (SameRow Q a o ∧ SameRow Q b o)) → OrbitFour Q e o r x y v g a b)

theorem column_turn (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (path : Columns Q e o S K L z b u h v g) :
    ∃ d, NormAt Q e o b d ∧ QuarterLaw Q e o u h v g d := by
  obtain ⟨_,nb,ru,rh,rv,rg,d,bd,area⟩ := columns_area w pin hi eq k' l' path
  obtain ⟨x,y,rx,ry,xv,yg,det,diag⟩ := flux_matrix w ru rh rv rg area
  have pd := endpoint_positive w nb bd
  obtain ⟨r,pr,m,rsq,md,unique⟩ := positive_scale w pin pd
  have law : Diagonal Q u v g o ↔ SquareMinusOne Q e o r x y v g :=
    (diag o).trans ⟨fun tr _ _ _ _ _ _ => scaled_square w pin rx ry rv rg tr det rsq md,
      scaled_converse w pin rx ry rv rg pd.2 det rsq md⟩
  exact ⟨d,bd,x,y,r,m,xv,yg,det,pr,rsq,md,unique,
    fun _ neg => (diag o).trans (matrix_square_iff w rx ry rv rg pd.2 det neg),law,
    fun tr _ _ => scaled_four w pin rx ry rv rg (ad_axis w rsq) (law.mp tr)⟩

#print axioms OrbitFour
#print axioms scaled_four
#print axioms QuarterLaw
#print axioms column_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
