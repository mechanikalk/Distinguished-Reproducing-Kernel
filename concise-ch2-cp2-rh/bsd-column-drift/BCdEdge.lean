import BWyPayExact
import BEOrder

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
variable {A B N : X} {α β γ δ η θ ι κ μ ν ξ : X}

/-- Since the complementary count N includes the unit, the two adjacent
    differences obey t + r = N x + p s. The omitted column r stays visible. -/
theorem bcd_edge_balance (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hN : rc_count Q e o N)
    (pd : am_mul Q e o p d m) (eq : BEEq Q e o p v c x u r)
    (ux : IntrinsicSum Q u y x) (xy : IntrinsicSum Q x b c)
    (box : Box Q e o v p) (ep : IntrinsicSum Q e p j) (Nv : IntrinsicSum Q N v j)
    (dy : IntrinsicSum Q y s d) (mb : IntrinsicSum Q b t m) :
    ∃ i a q, am_mul Q e o N x i ∧ am_mul Q e o p s a ∧
      IntrinsicSum Q i a q ∧ IntrinsicSum Q t r q := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨l,pp⟩ := plus p p
  obtain ⟨h,Y,H,g,_,vh,_,py,hx,yr,hc⟩ := bwy_pay_exact w hp eq ux box pp
  have eh := az_difference w (an_swap w ep) (an_swap w Nv) vh
  obtain ⟨i,nx,_⟩ := am_total w (cd_axis w hN) x
  have ib := defect_assoc w (an_swap w (ad_right w grp eh am_one_left hx nx)) xy hc
  obtain ⟨a,ps,_⟩ := am_total w (cd_axis w hp) s
  obtain ⟨q,ia⟩ := plus i a
  obtain ⟨z,gt⟩ := plus g t
  have im := az_rotate w ib mb gt
  have yq := az_rotate w (ag_distrib w dy py ps pd) (an_swap w ia) (an_swap w im)
  exact ⟨i,a,q,nx,ps,ia,az_difference w gt yq yr⟩

/-- The same clearing at both levels cancels the common contribution
    N l d exactly. The discrepancy between N B and N z is k r. -/
theorem bcd_edge_exact (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hN : rc_count Q e o N) (hk : rc_count Q e o k)
    (pa : am_mul Q e o p a d) (pd : am_mul Q e o p d m)
    (eq : BEEq Q e o p v c x u r) (ux : IntrinsicSum Q u y x)
    (xy : IntrinsicSum Q x b c) (box : Box Q e o v p)
    (ep : IntrinsicSum Q e p j) (Nv : IntrinsicSum Q N v j)
    (dy : IntrinsicSum Q y s d) (mb : IntrinsicSum Q b t m)
    (la : am_mul Q e o l a α) (ld : am_mul Q e o l d β)
    (UA : IntrinsicSum Q A α γ) (VB : IntrinsicSum Q B β δ)
    (NC : am_mul Q e o N γ η) (ND : am_mul Q e o N δ θ)
    (kU : am_mul Q e o k s η) (kV : am_mul Q e o k t θ)
    (pt : am_mul Q e o p A ι) (kx : am_mul Q e o k x κ)
    (sum : IntrinsicSum Q κ ι z) (NB : am_mul Q e o N B μ)
    (kr : am_mul Q e o k r ν) (Nz : am_mul Q e o N z ξ) :
    IntrinsicSum Q μ ν ξ := by
  have grp := an_group w
  have rN := cd_axis w hN
  obtain ⟨i,b',q,nx,ps,ib,tr⟩ := bcd_edge_balance w hp hN pd eq ux xy box ep Nv dy mb
  obtain ⟨g,pg,_⟩ := am_total w (cd_axis w hp) γ
  have ig := ag_distrib w UA pt (packet_commute w la pa ld) pg
  obtain ⟨h,kg⟩ := grp.reversible.toProbeSum.total κ g
  have zb := defect_assoc w sum ig kg
  obtain ⟨C,nk,_⟩ := am_total w rN κ
  obtain ⟨D',ng,_⟩ := am_total w rN g
  obtain ⟨E,nh,_⟩ := am_total w rN h
  obtain ⟨F,kq,_⟩ := am_total w (cd_axis w hk) q
  have ki := packet_commute w nx kx nk
  have kb := packet_commute w ps kU (packet_commute w NC pg ng)
  have fe := grp.single (ag_distrib w ib ki kb kq) (ag_distrib w kg nk ng nh)
  have paid := ag_distrib w tr kV kr (am_move w kq am_refl am_refl fe)
  obtain ⟨H,nb,_⟩ := am_total w rN β
  exact an_swap w (az_difference w paid (an_swap w (ag_distrib w zb Nz nb nh))
    (an_swap w (ag_distrib w VB NB nb ND)))

/-- For a live N, dropping the counted omitted column gives B ≤ k x + p A.
    The reading x may be signed. -/
theorem bcd_edge (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o)
    (_hl : rc_count Q e o l) (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (pa : am_mul Q e o p a d) (pd : am_mul Q e o p d m)
    (eq : BEEq Q e o p v c x u r) (ux : IntrinsicSum Q u y x)
    (xy : IntrinsicSum Q x b c) (box : Box Q e o v p)
    (ep : IntrinsicSum Q e p j) (Nv : IntrinsicSum Q N v j)
    (dy : IntrinsicSum Q y s d) (mb : IntrinsicSum Q b t m)
    (la : am_mul Q e o l a α) (ld : am_mul Q e o l d β)
    (UA : IntrinsicSum Q A α γ) (VB : IntrinsicSum Q B β δ)
    (NC : am_mul Q e o N γ η) (ND : am_mul Q e o N δ θ)
    (kU : am_mul Q e o k s η) (kV : am_mul Q e o k t θ)
    (pt : am_mul Q e o p A ι) (kx : am_mul Q e o k x κ)
    (sum : IntrinsicSum Q κ ι z)
    (hA : rc_count Q e o A) (hB : rc_count Q e o B) (hx : Whole Q e o x) :
    Within Q e o B z := by
  obtain ⟨μ,NB,_⟩ := am_total w (cd_axis w hN) B
  obtain ⟨ν,hν,kr⟩ := cd_mul w hk hr
  obtain ⟨ξ,Nz,_⟩ := am_total w (cd_axis w hN) z
  have paid := bcd_edge_exact w hp hN hk pa pd eq ux xy box ep Nv dy mb la ld
    UA VB NC ND kU kV pt kx sum NB kr Nz
  have le : Within Q e o μ ξ := ⟨ν,hν,paid⟩
  rcases whole_add w (whole_mul w (.inl hk) hx kx) (.inl (count_mul w hp hA pt)) sum
    with hz|⟨i,hi,iz⟩
  · exact be_order w hN nN hB hz NB Nz le
  have back : Within Q e o z B := within_trans w ⟨i,hi,an_swap w iz⟩
    ⟨B,hB,((an_group w).reversible.toProbeSum.zero (ra_origin w) B).1⟩
  have same := (am_cancel w nN NB Nz).mpr
    (count_bound_antisymm w le (be_mono w hN back Nz NB))
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr same⟩

#print axioms bcd_edge_balance
#print axioms bcd_edge_exact
#print axioms bcd_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
