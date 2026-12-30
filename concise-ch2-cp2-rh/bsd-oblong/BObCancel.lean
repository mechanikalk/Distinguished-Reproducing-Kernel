import BRootReturn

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

/-- The two products share the factor r s t j. On removing that
    factor their difference is r k minus t i, exactly twice d.
    The identity also holds at either zero endpoint. -/
theorem bob_cancel (w : rw_marked Q e o f M D P) {M' R T e' f' : X}
    (hr : rc_count Q e o r) (hd : rc_count Q e o d) (hi : rc_count Q e o i)
    (ij : IntrinsicSum Q i e j) (jk : IntrinsicSum Q j e k)
    (di : IntrinsicSum Q d i r) (rs : IntrinsicSum Q r e s) (st : IntrinsicSum Q s e t)
    (rs' : am_mul Q e o r s N) (st' : am_mul Q e o s t M')
    (rr : am_mul Q e o r r R) (tt : am_mul Q e o t t T)
    (ij' : am_mul Q e o i j a) (jk' : am_mul Q e o j k b)
    (Na : am_mul Q e o N a x) (Mb : am_mul Q e o M' b y)
    (Ry : am_mul Q e o R y v) (Tx : am_mul Q e o T x u)
    (Nt : am_mul Q e o N t c) (cj : am_mul Q e o c j e')
    (de : am_mul Q e o d e' f') (ff : IntrinsicSum Q f' f' h) :
    IntrinsicSum Q u h v := by
  have grp := an_group w
  obtain ⟨p,two⟩ := grp.reversible.toProbeSum.total e e
  have hp := rc_succ (count_one w) two
  have hj := rc_succ hi ij
  have hs := rc_succ hr rs
  obtain ⟨A',hA,ti⟩ := cd_mul w (rc_succ hs st) hi
  obtain ⟨B',hB,rk⟩ := cd_mul w hr (rc_succ hj jk)
  obtain ⟨D',_,pd⟩ := cd_mul w hp hd
  obtain ⟨m,_,ri⟩ := cd_mul w hr hi
  obtain ⟨l,_,pi⟩ := cd_mul w hp hi
  obtain ⟨q,_,pr⟩ := cd_mul w hp hr
  have ml := ad_right w grp (az_rotate w rs two st) ri pi ti
  have lD := ag_distrib w (an_swap w di) pi pd pr
  have mq := ag_distrib w (az_rotate w ij two jk) ri (aq_comm w pr (cd_axis w hr)) rk
  have gain := defect_assoc w ml lD mq
  obtain ⟨g,TN,_⟩ := am_total w (ad_axis w Tx) N
  have ct := am_compose w Nt tt (aq_comm w TN (ad_axis w Nt))
  have left := aq_quad w ct (aq_comm w ij' (cd_axis w hj)) cj ti (am_compose w TN Na Tx)
  have Mr := aq_comm w (bhc_assoc w rs' st' Nt) (ad_axis w Mb)
  obtain ⟨z,RM,_⟩ := am_total w (ad_axis w Ry) M'
  have cr := am_compose w Mr rr (aq_comm w RM (ad_axis w Mb))
  have right := aq_quad w cr jk' cj rk (am_compose w RM Mb Ry)
  have mid := am_compose w pd de ((ri_double w two).mpr ff)
  exact ad_right w grp gain (aq_comm w left (cd_axis w hA)) mid (aq_comm w right (cd_axis w hB))

#print axioms bob_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
