import RHPolarGap
import RHCubeBound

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
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- The signed denominator takes positive values arbitrarily close to
    zero inside the ball. D=b/(1+b) gives a nonzero point for every b>0. -/
theorem polar_approach (w : rw_marked Q e o f M D P) (pb : ro_positive Q e o b) :
    ∃ x d, rball Q e o x ∧ ¬ SameRow Q x o ∧ hs_pair Q e o false e x e x d ∧
      ro_positive Q e o d ∧ ro_less Q e o d b := by
  have rb := am_star_axis w (ro_self w pb.1)
  obtain ⟨j,rj,eb,_⟩ := ah_sum w am_unit rb
  have pj := ro_rise w (ro_unit w).1 pb eb
  obtain ⟨a,ra,_,_,ja,aj,_⟩ := am_inverse w rj pj.2
  have pa := inverse_positive w pj ja
  obtain ⟨d,ab,_⟩ := am_total w ra b
  have pd := ro_times w pa pb ab
  have ad := ag_distrib w eb (am_one_right w ra) ab aj
  obtain ⟨x,bx,base⟩ := (shell_ball_range w).mpr ⟨pd,a,an_swap w ad,pa.1⟩
  have de : ro_less Q e o d e := ⟨a,pa,an_swap w ad⟩
  have ae : ro_less Q e o a e := ⟨d,pd,ad⟩
  have db := (ro_dilate w pb (aq_comm w ab rb) (am_one_right w rb)).mp ae
  refine ⟨x,d,bx,?_,base,pd,db⟩
  intro xo
  have zero := ap_compat w (ap_zero w x) (am_rev xo) am_refl am_refl
  have eq := (shell_equations (p:=e) w zero).2.mp base
  exact ro_strict w de ((rc_add_zero w am_refl).mp eq)

/-- The rate equations in the ball force H to approach two from
    above, uniformly as the positive diagonal D approaches zero. -/
def PolarLimit (Q : X → X → Prop) (e o : X) :=
  (∀ b, ro_positive Q e o b → ∃ x d, rball Q e o x ∧ ¬ SameRow Q x o ∧
    hs_pair Q e o false e x e x d ∧ ro_positive Q e o d ∧ ro_less Q e o d b) ∧
  ∀ i t, IntrinsicSum Q e e i → ro_positive Q e o t →
    ∃ b, ro_positive Q e o b ∧ ∀ x n d r a p q k h,
      rball Q e o x → ap_value Q e o x x n → hs_pair Q e o false e x e x d →
      ro_real_square Q e o r → am_mul Q e o r r n →
      am_mul Q e o a r e → IntrinsicSum Q a a p → IntrinsicSum Q p a q →
      IntrinsicSum Q q r k → IntrinsicSum Q h h k → ro_less Q e o d b →
        ∃ u, IntrinsicSum Q i u h ∧ ro_positive Q e o u ∧ ro_less Q e o u t

theorem polar_limit (w : rw_marked Q e o f M D P) : PolarLimit Q e o := by
  refine ⟨fun _ pb => polar_approach w pb,?_⟩
  intro i t two pt
  obtain ⟨y,py,yy,_⟩ := shell_tolerance w pt
  obtain ⟨b,pb,bound⟩ := polar_reciprocal_bound w py
  refine ⟨b,pb,?_⟩
  intro x n d r a p q k h bx xx base rr rn ar aa pa qr hh db
  obtain ⟨δ,_,_,_,rd,pδ,_,nl,dl,_⟩ := shell_squeeze w xx base bx rr rn
  have pr : ro_positive Q e o r := ⟨rr,fun z => am_one_live w ((am_zero w ar).mpr (.inr z))⟩
  obtain ⟨g,_,_,u,gr,_,_,_,_,iu,pu,ctrl⟩ := polar_excess w two pr pδ rd ar aa pa qr hh
  exact ⟨u,iu,pu,ctrl y t (bound r δ g pr rd gr (shell_below w dl nl db)) yy⟩

#print axioms polar_approach
#print axioms PolarLimit
#print axioms polar_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
