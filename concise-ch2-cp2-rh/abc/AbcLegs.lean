import AbcOddLeg

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Count roots of all three rows of a sum. -/
def AbcLegs (Q : X → X → Prop) (e o i j k x y z : X) : Prop :=
  rc_count Q e o x ∧ rc_count Q e o y ∧ rc_count Q e o z ∧
  am_mul Q e o x x i ∧ am_mul Q e o y y j ∧ am_mul Q e o z z k

theorem abc_coprime_square (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (hy : rc_count Q e o y)
    (cop : CountCoprime Q e o x y) (xx : am_mul Q e o x x i)
    (yy : am_mul Q e o y y j) : CountCoprime Q e o i j := by
  intro h hh dhi dhj
  rcases hs_row_cases w h e with he|ne
  · exact he
  have nh : ¬ SameRow Q h o := by
    obtain ⟨_,_,mul⟩ := dhi
    exact fun ho => aq_live w xx nx nx ((am_zero w mul).mpr (.inl ho))
  obtain ⟨p,hp,ph⟩ := count_prime_factor w hh nh ne
  have px := count_euclid w hp hx hx xx (cd_trans w ph dhi)
  have py := count_euclid w hp hy hy yy (cd_trans w ph dhj)
  exact (hp.2.2.1 (cop p hp.1 (px.elim (fun h => h) (fun h => h))
    (py.elim (fun h => h) (fun h => h)))).elim

theorem abc_point_swap (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) : AbcPoint Q e o b a c n r := by
  obtain ⟨ha,hb,na,nb,cop,sum,⟨m,ab,mc⟩,rad⟩ := point
  exact ⟨hb,ha,nb,na,fun p hp pb pa => cop p hp pa pb,an_swap w sum,
    ⟨m,aq_comm w ab (cd_axis w hb),mc⟩,rad⟩

theorem abc_square_point (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (cop : CountCoprime Q e o x y) (xx : am_mul Q e o x x i)
    (yy : am_mul Q e o y y j) (sum : IntrinsicSum Q i j k) :
    ∃ m s, AbcPoint Q e o i j k m s := by
  have hi := count_mul w hx hx xx
  have hj := count_mul w hy hy yy
  have ni := aq_live w xx nx nx
  have nj := aq_live w yy ny ny
  obtain ⟨K,m,s,point⟩ := abc_point_exists w hi hj ni nj (abc_coprime_square w hx nx hy cop xx yy)
  obtain ⟨_,_,_,_,icop,ij,⟨t,prod,tm⟩,rad⟩ := point
  exact ⟨m,s,hi,hj,ni,nj,icop,sum,⟨t,prod,am_move w tm am_refl
    ((an_group w).single ij sum) am_refl⟩,rad⟩

#print axioms AbcLegs
#print axioms abc_coprime_square
#print axioms abc_point_swap
#print axioms abc_square_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
