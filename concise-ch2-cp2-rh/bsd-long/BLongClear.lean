import BMagReturn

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

/-- A single cleared reciprocal weight absorbs the factor d and
    the same doubling on both sides of the comparison. -/
theorem blong_double (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hl : rc_count Q e o l)
    (hw : Aligned Q e x) (dq : am_mul Q e o d q l)
    (qy : am_mul Q e o q y z) (yv : am_mul Q e o y v x)
    (dv : am_mul Q e o d v c) (cc : IntrinsicSum Q c c h)
    (ll : IntrinsicSum Q l l b) (bx : am_mul Q e o b x a) : am_mul Q e o z h a := by
  obtain ⟨j,lx,_⟩ := am_total w (cd_axis w hl) x
  have zc := aq_quad w (aq_comm w dq (cd_axis w hq)) yv qy dv lx
  have jj := ag_distrib w ll (aq_comm w lx hw) (aq_comm w lx hw) (aq_comm w bx hw)
  obtain ⟨k,zh,_⟩ := am_total w (ad_axis w zc) h
  exact am_move w zh am_refl am_refl ((an_group w).single (ag_distrib w cc zc zc zh) jj)

/-- Write z = (l/d)y and i = r-d. The exact identity
    n i² z + nl (i y) = nr (i z) restores the two signed scans. -/
theorem blong_restore (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (hr : rc_count Q e o r)
    (hb : rc_count Q e o b) (hk : Aligned Q e k) (di : IntrinsicSum Q d i r)
    (dq : am_mul Q e o d q l) (qy : am_mul Q e o q y z)
    (iy : am_mul Q e o i y j) (iz : am_mul Q e o i z k)
    (ii : am_mul Q e o i i a) (na : am_mul Q e o n a b)
    (nl : am_mul Q e o n l p) (nr : am_mul Q e o n r t)
    (pj : am_mul Q e o p j u) (tk : am_mul Q e o t k v)
    (zb : am_mul Q e o z b x) : IntrinsicSum Q x u v := by
  obtain ⟨m,ly,_⟩ := am_total w (cd_axis w hl) y
  have dz := bhc_assoc w dq qy ly
  obtain ⟨g,lj,_⟩ := am_total w (ad_axis w ly) j
  have dk := packet_commute w iz dz (packet_commute w ly iy lj)
  obtain ⟨h,ik,_⟩ := am_total w (ad_axis w iz) k
  have az := am_compose w ii iz ik
  obtain ⟨s,rk,_⟩ := am_total w (cd_axis w hr) k
  have hd := ag_distrib w (an_swap w di) (aq_comm w ik hk)
    (aq_comm w dk hk) (aq_comm w rk hk)
  exact ag_distrib w hd (bhc_assoc w na az (aq_comm w zb (cd_axis w hb)))
    (bhc_assoc w nl lj pj) (bhc_assoc w nr rk tk)

#print axioms blong_double
#print axioms blong_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
