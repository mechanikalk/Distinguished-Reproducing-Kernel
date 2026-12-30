import BOOrder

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- Compare the two depth tests using precisely the representatives
    of the coefficient and chord observations. -/
def BOResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BTResult Q e o K L ∧ ∀ i, Turn Q e o i →
    ∃ n p q a j k N, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧
      IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
      IntrinsicSum Q e n q ∧ IntrinsicSum Q q a o ∧ am_mul Q e o n n j ∧
      am_mul Q e o j n k ∧ am_mul Q e o q j N ∧
      ∀ d, rc_count Q e o d → ¬ SameRow Q d o →
        (∃ c W u A J H E F, hs_cube Q e o d c ∧ IntrinsicSum Q W d o ∧
          am_mul Q e o u n d ∧ am_mul Q e o q d A ∧ am_mul Q e o A d J ∧
          IntrinsicSum Q A A H ∧ IntrinsicSum Q H E o ∧ IntrinsicSum Q J F o) ∧
        ∀ c W u A J H E F, hs_cube Q e o d c → IntrinsicSum Q W d o →
          am_mul Q e o u n d → am_mul Q e o q d A → am_mul Q e o A d J →
          IntrinsicSum Q A A H → IntrinsicSum Q H E o → IntrinsicSum Q J F o →
          BNFamily Q e o i p n q N d c W u ∧ BZLaw Q e o n q d c u A J ∧
          BYCounts Q e o i n q d c ∧ BWArithmetic Q e o n q a j k d c u A J E F ∧
          BWTriple Q e o q d c W j k A J ∧ BWRemainders Q e o n q j k d c E F ∧
          BTLocal Q e o n q d c ∧ BTPoints Q e o n q j k d c W u A J ∧
          BTLine Q e o n q d c A J ∧ BOOrder Q e o n q a j k d c u A J

theorem bo_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BOResult Q e o K L := by
  have prior := bt_result w kc lc
  refine ⟨prior,?_⟩
  intro i hi
  obtain ⟨n,p,q,a,j,k,N,two,prime,ei,hp,pn,en,qa,nn,jn,qj,all⟩ := prior.2 i hi
  refine ⟨n,p,q,a,j,k,N,two,prime,ei,hp,pn,en,qa,nn,jn,qj,?_⟩
  intro d hd nd
  obtain ⟨witness,each⟩ := all d hd nd
  refine ⟨witness,?_⟩
  intro c W u A J H E F cube Wd un qd Ad aa he jf
  obtain ⟨old,law,counts,arith,triple,rem,localTest,points,line⟩ :=
    each c W u A J H E F cube Wd un qd Ad aa he jf
  exact ⟨old,law,counts,arith,triple,rem,localTest,points,line,
    bo_order w two en qa hd nd qd Ad jf counts arith triple points⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bo_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BOResult Q e o K L ∧ hs_member K L (BOResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bo_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BOResult
#print axioms bo_result
#print axioms bo_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
