import BHTrace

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


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

/-- The size count exists for every accepted square reading. -/
theorem bh_size (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (pt : BJPoint Q e o c x Y) (sq : BJTrace Q e o K L i p x) :
    ∃ C, BHSize Q e o n q x C := by
  have grp := an_group w
  obtain ⟨t,read,hit⟩ := sq
  obtain ⟨r,xr⟩ := grp.reversible.toProbeSum.total x n
  obtain ⟨nr,sr⟩ := (bp_filter w kc lc hi hp pn two en curve nn qj pt.1 pt.2.1 pt.2.2 xr read).mp hit
  obtain ⟨a,b,A,B,ha,hb,nb,cop,aa,bb,Br⟩ := bh_ratio w sr
  have nA := aq_live w Br (aq_live w bb nb nb) nr
  have na := fun ao => nA ((am_zero w aa).mpr (.inl ao))
  have hA := count_mul w ha ha aa
  have hB := count_mul w hb hb bb
  have hq := rc_succ (rc_succ (count_one w) two) (an_swap w en)
  obtain ⟨F,hF,qB⟩ := cd_mul w hq hB
  obtain ⟨U,FU⟩ := grp.reversible.onto F A
  have wu := bh_diff w hF hA FU
  obtain ⟨V,UU,_⟩ := am_total w (am_star_axis w (whole_real w wu)) U
  obtain ⟨R,hR,BB⟩ := cd_mul w hB hB
  obtain ⟨T,hT,qR⟩ := cd_mul w hq hR
  obtain ⟨H,VT⟩ := grp.reversible.toProbeSum.total V T
  obtain ⟨d,ed,probe⟩ := read
  obtain ⟨z,dd,_⟩ := am_total w (az_diff_axis w am_unit (zr_axis w pt.1) ed) d
  have qz := (hj_trace w kc lc hi hp pn dd en).mp probe
  have Rt := bh_trace w en ed xr dd qz Br qB FU UU BB qR VT
  obtain ⟨g,rg,gg⟩ := hit
  obtain ⟨l,Bl,_⟩ := am_total w (cd_axis w hB) g
  obtain ⟨C,hC,CC⟩ := bh_root w (count_add w (whole_square w wu UU) hT VT)
    ⟨l,zr_mul w (zr_whole w (.inl hB)) rg Bl,aq_quad w BB gg Bl Bl Rt⟩
  exact ⟨C,r,a,b,A,B,xr,Br,ha,hb,hC,na,nb,cop,aa,bb,F,U,V,R,T,H,qB,FU,UU,BB,qR,VT,CC⟩

#print axioms bh_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
