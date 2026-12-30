import BWTriple
import BWRemainders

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

/-- Use the actual constants of the two measurements for every
    nonzero count. The coefficient test uses that same scale. -/
def BWResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BNResult Q e o K L ∧ ∀ i, Turn Q e o i →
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
          BWTriple Q e o q d c W j k A J ∧ BWRemainders Q e o n q j k d c E F

theorem bw_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BWResult Q e o K L := by
  have prior := bn_result w kc lc
  refine ⟨prior,?_⟩
  intro i hi
  obtain ⟨n,p,q,j,N,l,two,prime,ei,hp,pn,en,nn,qj,qq,all,_⟩ := prior.2 i hi
  have grp := an_group w
  have hq := count_add w (count_one w) prime.1 en
  obtain ⟨a,qa⟩ := grp.reversible.onto q o
  obtain ⟨k,_,jn⟩ := cd_mul w (count_mul w prime.1 prime.1 nn) prime.1
  refine ⟨n,p,q,a,j,k,N,two,prime,ei,hp,pn,en,qa,nn,jn,qj,?_⟩
  intro d hd nd
  obtain ⟨⟨c,W,u,cube,Wd,un⟩,family⟩ := all d hd nd
  constructor
  · obtain ⟨A,ha,qd⟩ := cd_mul w hq hd
    obtain ⟨J,_,Ad⟩ := cd_mul w ha hd
    obtain ⟨H,aa⟩ := grp.reversible.toProbeSum.total A A
    obtain ⟨E,he⟩ := grp.reversible.onto H o
    obtain ⟨F,jf⟩ := grp.reversible.onto J o
    exact ⟨c,W,u,A,J,H,E,F,cube,Wd,un,qd,Ad,aa,he,jf⟩
  intro b V v A J H E F db vd vn qd Ad aa he jf
  obtain ⟨base,smooth,hu,nu,_,_,counts,_⟩ := family b V v db vd vn
  have hJ := count_mul w (count_mul w hq hd qd) hd Ad
  have nq := (count_prime_three w two (an_swap w en)).2.1
  have nJ := aq_live w Ad (aq_live w qd nq nd) nd
  have law := bz_law w kc lc hi hp pn two en nn qj qq db hu nu vn qd Ad prime hd
  have arithmetic := bw_arithmetic w kc lc hi hp pn two en nn qj qq db hu nu vn qd Ad
    aa he jf hJ nJ jn qa (zr_whole w (.inl hd)) smooth law
  have nW := fun wo => nd ((rc_add_zero w wo).mp (an_swap w vd))
  exact ⟨base,law,counts,arithmetic,
    bw_triple w two en nn jn (zr_whole w (.inl hd)) db qd Ad aa he jf hJ nJ arithmetic vd nW base,
    bw_remainders w two en nn jn hd db qd Ad aa he jf counts⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bw_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BWResult Q e o K L ∧ hs_member K L (BWResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bw_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BWResult
#print axioms bw_result
#print axioms bw_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
