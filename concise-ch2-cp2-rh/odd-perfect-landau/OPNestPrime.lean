import OPNestSparse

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

/-- The prime p reads the even input x above b with cofactor q. -/
def OPNestRead (Q : X → X → Prop) (e o d b p q : X) : Prop :=
  CountPrime Q e o p ∧ rc_count Q e o q ∧
    ∃ x a n, rc_count Q e o x ∧ Smaller Q e o b x ∧ CountDvd Q e o d x ∧
      Smaller Q e o x p ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ am_mul Q e o p q n

/-- If prime norms occur above every bound, any prescribed count
    of distinct marks can be read with the unit cofactor. The next
    input exceeds the product of the earlier marks. -/
theorem op_nest_prime {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (many : ∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n)
    (hb : rc_count Q e o b) (hH : rc_count Q e o H) :
    ∃ S v, OPRowProduct Q e o S H v ∧ ∀ p, S p → OPNestRead Q e o d b p e := by
  have one := count_one w
  have hd := rc_succ one two
  have plus := (an_group w).reversible.toProbeSum.total
  refine rc_induct hH (fun i => ∃ S v, OPRowProduct Q e o S i v ∧
    ∀ p, S p → OPNestRead Q e o d b p e) ?_ ?_
  · intro i io
    exact ⟨fun _ => False,e,fun R start _ => start _ _ _ (fun _ h => h) io am_refl,
      fun _ h => h.elim⟩
  rintro i j _ ⟨S,u,old,all⟩ ij
  have hu := (op_row_counts w old).2
  have nu := op_delete_live w old (fun p sp => (all p sp).1.2.1)
  obtain ⟨s,bu⟩ := plus b u
  obtain ⟨t,se⟩ := plus s e
  have hs := count_add w hb hu bu
  obtain ⟨x,a,n,hx,tx,xx,ae,hp⟩ := many t (rc_succ hs se)
  have ex := op_limit_strict w one hx ⟨s,hs,an_swap w se⟩ tx
  have nx := op_pow_positive w ex
  have dx := (cd_decide w hd hx).resolve_right fun odd => read_no_back w ex
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((op_square_odd w two hx odd xx ae).2.mp hp)⟩
  have xn := op_limit_strict w hx hp.1
    (divisor_within w hx (aq_live w xx nx nx) ⟨x,hx,xx⟩) ⟨e,one,am_one_live w,ae⟩
  have sx := op_limit_strict w hs hx ⟨e,one,se⟩ tx
  have bx := op_limit_strict w hb hx ⟨u,hu,bu⟩ sx
  have hit : OPNestRead Q e o d b n e :=
    ⟨hp,one,x,a,n,hx,bx,dx,xn,xx,ae,am_one_right w (cd_axis w hp.1)⟩
  obtain ⟨g,hg,_,ug⟩ := op_limit_strict w hu hx ⟨b,hb,an_swap w bu⟩ sx
  have keep : ∀ p, S p → OPNestRead Q e o d b p e ∧ ¬ SameRow Q p n := by
    intro p sp
    refine ⟨all p sp,fun pn => read_no_back w xn ?_⟩
    have div := cd_move w (op_delete_divides w old p sp) pn am_refl
    exact within_trans w (divisor_within w hp.1 nu div) ⟨g,hg,ug⟩
  obtain ⟨v,_,nv⟩ := cd_mul w hp.1 hu
  obtain ⟨R,prod,sub⟩ := op_crowd_insert (A := fun p => OPNestRead Q e o d b p e)
    old hp.1 hit keep ij nv
  exact ⟨R,v,prod,sub⟩

#print axioms OPNestRead
#print axioms op_nest_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
