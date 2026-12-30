import OPBothRemoved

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

/-- Removing the full power of a prime in the first factor leaves it
    absent from both the remaining factor and the second input. The
    same power therefore contributes to both scans. -/
theorem op_coprime_product (w : rw_marked Q e o f M D P)
    (cop : CountCoprime Q e o a b) (ab : am_mul Q e o a b n)
    (first : DivisorRead Q e o a i u) (second : DivisorRead Q e o b j v)
    (read : DivisorRead Q e o n c s) : am_mul Q e o u v s := by
  have hb := (count_read_counts w second.2).1
  refine row_count_descent w (fun x => ∀ y l t z r, CountCoprime Q e o x b →
    am_mul Q e o x b y → DivisorRead Q e o x l t → DivisorRead Q e o y z r →
    am_mul Q e o t v r) ?_ (count_read_counts w first.2).1 n i u c s cop ab first read
  intro x hx ih y l t z r dis xy curr whole
  rcases hs_row_cases w x e with xe|ne
  · have te := (divisor_read_unique w curr (readings_unit w).1 xe).2
    have yb := am_congr w xy am_one_left xe am_refl
    have rv := (divisor_read_unique w whole second yb).2
    exact am_move w am_one_left (am_rev te) am_refl (am_rev rv)
  obtain ⟨p,hp,px⟩ := count_prime_factor w hx curr.1 ne
  obtain ⟨k,d,m,h,q,l',f',_,pow,dm,free,power,base,_,qf⟩ := op_split_read w hp curr
  have hm := (count_read_counts w base.2).1
  have hd := (count_read_counts w power.2).1
  have md := aq_comm w dm (cd_axis w hm)
  have nde : ¬ SameRow Q d e := fun de =>
    free (cd_move w px am_refl (am_congr w dm am_one_left de am_refl))
  have drop := cd_drop w hm hd curr.1 md nde
  have smaller : CountCoprime Q e o m b :=
    fun c hc cm cb => dis c hc (cd_trans w cm ⟨d,hd,md⟩) cb
  obtain ⟨g,hg,mb⟩ := cd_mul w hm hb
  have ng : ¬ SameRow Q g o := fun go => ((am_zero w mb).mp go).elim base.1 second.1
  obtain ⟨c',u',inner,_⟩ := divisor_read_exists w hg ng
  have fv := ih m hm drop g l' f' c' u' smaller mb base inner
  have absent : ¬ CountDvd Q e o p g := fun pg =>
    (count_euclid w hp hm hb mb pg).elim free (fun pb => hp.2.2.1 (dis p hp.1 px pb))
  obtain ⟨_,dg,_⟩ := am_total w (cd_axis w hd) g
  have dy := am_move w dg am_refl am_refl (am_rev (am_assoc w dm mb xy dg))
  exact am_compose w qf fv (op_chain_product w hp pow absent dy power inner whole).2

#print axioms op_coprime_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
