import BKrBase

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
variable {A N E U g w' : X} {α β κ : X}

/-- On moving from d to p d, the cleared numerators satisfy
    (m + b + r) + N x = p (d + y) + (r + r). -/
theorem bkr_balance (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hN : rc_count Q e o N)
    (pd : am_mul Q e o p d m) (eq : BEEq Q e o p E c x U r)
    (ux : IntrinsicSum Q U y x) (xy : IntrinsicSum Q x b c)
    (box : Box Q e o E p) (ep : IntrinsicSum Q e p j) (Nv : IntrinsicSum Q N E j)
    (rr : IntrinsicSum Q r r a) (dy : IntrinsicSum Q d y s)
    (mb : IntrinsicSum Q m b α) (br : IntrinsicSum Q α r β) :
    ∃ i f' q, am_mul Q e o N x i ∧ am_mul Q e o p s f' ∧
      IntrinsicSum Q β i q ∧ IntrinsicSum Q f' a q := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨l,pp⟩ := plus p p
  obtain ⟨h,Y,H,g,_,vh,_,py,hx,yr,hc⟩ := bwy_pay_exact w hp eq ux box pp
  have eh := az_difference w (an_swap w ep) (an_swap w Nv) vh
  obtain ⟨i,nx,_⟩ := am_total w (cd_axis w hN) x
  have ib := defect_assoc w (an_swap w (ad_right w grp eh am_one_left hx nx)) xy hc
  obtain ⟨f',ps,_⟩ := am_total w (cd_axis w hp) s
  obtain ⟨k,mg⟩ := plus m g
  have ai := defect_assoc w mb (an_swap w ib) mg
  have fr := defect_assoc w (ag_distrib w dy pd py ps) yr mg
  obtain ⟨q,kr⟩ := plus k r
  exact ⟨i,f',q,nx,ps,bp_swap w ai kr br,az_rotate w fr rr kr⟩

/-- The two copies of the omitted reading fit into p times the
    preceding omitted reading. Cancel the same positive grid count
    on both sides, keeping the sign of x throughout. -/
theorem bkr_edge (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o)
    (hl : rc_count Q e o l) (pd : am_mul Q e o p d m)
    (eq : BEEq Q e o p E c x U r) (ux : IntrinsicSum Q U y x)
    (xy : IntrinsicSum Q x b c) (box : Box Q e o E p)
    (ep : IntrinsicSum Q e p j) (Nv : IntrinsicSum Q N E j)
    (rr : IntrinsicSum Q r r a) (pA : am_mul Q e o p A g) (le : Within Q e o a g)
    (old : BKrPay Q e o l N d y A u) (new : BKrPay Q e o l N m b r v)
    (pu : am_mul Q e o p u w') (lx : am_mul Q e o l x κ)
    (sum : IntrinsicSum Q v κ z) (hu : rc_count Q e o u)
    (hv : rc_count Q e o v) (hx : Whole Q e o x) : Within Q e o z w' := by
  obtain ⟨s,t,h,dy,sa,lt,Nu⟩ := old
  obtain ⟨α,β,k,mb,br,lb,Nv'⟩ := new
  obtain ⟨i,f',q,nx,ps,bi,fa⟩ := bkr_balance w hp hN pd eq ux xy box ep Nv rr dy mb br
  obtain ⟨T,pt,_⟩ := am_total w (cd_axis w hp) t
  have qT := bds_harmonic_add w (bo_inside w) le fa (ag_distrib w sa ps pA pt)
  obtain ⟨j',Nj,_⟩ := am_total w (cd_axis w hN) κ
  obtain ⟨l',lq,_⟩ := am_total w (cd_axis w hl) q
  obtain ⟨W,Nw,_⟩ := am_total w (cd_axis w hN) w'
  obtain ⟨Z,Nz,_⟩ := am_total w (cd_axis w hN) z
  have lZ := (an_group w).single (ag_distrib w bi lb (packet_commute w nx lx Nj) lq)
    (ag_distrib w sum Nv' Nj Nz)
  have lT := packet_commute w pt lt (packet_commute w Nu pu Nw)
  have hz := whole_add w (.inl hv) (whole_mul w (.inl hl) hx lx) sum
  exact bcd_order w hN nN hz (.inl (count_mul w hp hu pu)) Nz Nw
    (be_mono w hl qT (am_move w lq am_refl am_refl lZ) lT)

#print axioms bkr_balance
#print axioms bkr_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
