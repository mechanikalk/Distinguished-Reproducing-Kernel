import BCStep
import BCFactor
import BPFilter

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


variable {g h A B C G H R S T U V W Y Z : X}

/-- The second test sees only the displacement b and its prime trace T.
    Both signs of its square root are allowed. -/
def BCSecond (Q : X → X → Prop) (e o b T : X) : Prop :=
  ∃ B s S, ZRational Q e o B ∧ am_mul Q e o B B T ∧
    IntrinsicSum Q b B s ∧ IntrinsicSum Q s s S ∧ BPSquare Q e o S

/-- Recover a signed square root of the third distance from the
    intercept, keeping its sign in the line equation. -/
theorem bc_ratio (w : rw_marked Q e o f M D P)
    (rr : ZRational Q e o r) (rd : ZRational Q e o d) (nr : ¬ SameRow Q r o)
    (sq : am_mul Q e o r r R) (prod : am_mul Q e o R t k) (dd : am_mul Q e o d d k) :
    ∃ u, ZRational Q e o u ∧ am_mul Q e o r u d ∧ am_mul Q e o u u t := by
  obtain ⟨u,ur⟩ := ap_divide w (zr_axis w rr) (zr_axis w rd) nr
  have ru := aq_comm w ur (zr_axis w rr)
  obtain ⟨U,uu,_⟩ := am_total w (ad_axis w ur) u
  obtain ⟨_,rU,_⟩ := am_total w (ad_axis w prod) U
  have val := rr_square_product w sq uu ru rU
  have eq := (am_cancel w (aq_live w sq nr nr) rU prod).mpr (am_congr w val dd am_refl am_refl)
  exact ⟨u,bp_div w rr rd nr ru,ru,am_move w uu am_refl am_refl eq⟩

theorem bc_necessary (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (eb : IntrinsicSum Q e b z) (read : BPTrace Q e o K L i p z T)
    (zt : IntrinsicSum Q z n t) (nt : ¬ SameRow Q t o)
    (from' : BPFromContact Q e o c z) : BCSecond Q e o b T := by
  have grp := an_group w
  have one := zr_whole w (.inl (count_one w))
  obtain ⟨x,y,m,h,U,rx,ry,pt,hit,xx,hz,mm⟩ := from'
  have ny := bp_contact_live w curve.1 pt hit
  obtain ⟨M',d,Z,rm,rd,rz,_,_,third,uniq,_⟩ :=
    (bp_double w kc lc hi hp pn two en curve rx ry pt).2.mpr ny
  obtain ⟨H,V,xx',hz',mm'⟩ := third.1
  have eq := uniq m hit
  have Zz := grp.cancel ((ag_rows w (grp.single xx' xx) am_refl am_refl).mp hz')
    hz (am_congr w mm' mm eq eq)
  have eZ := (ag_rows w am_refl am_refl (am_rev Zz)).mp eb
  have Zt := (ag_rows w (am_rev Zz) am_refl am_refl).mp zt
  obtain ⟨r,xr⟩ := grp.reversible.toProbeSum.total x n
  have rr := zr_add w rx (zr_add w one one two) xr
  have nr := fun ro => ny ((bp_blank w curve rx pt xr).mpr ro)
  obtain ⟨R,sq,_⟩ := am_total w (zr_axis w rr) r
  obtain ⟨k,dd,_⟩ := am_total w (zr_axis w rd) d
  have prod := (third.2.1 r r t R k xr xr Zt sq).mpr dd
  obtain ⟨u,rat,ru,uu⟩ := bc_ratio w rr rd nr sq prod dd
  obtain ⟨v,mu,_⟩ := am_total w (zr_axis w rm) u
  obtain ⟨B,rv⟩ := grp.reversible.toProbeSum.total r v
  obtain ⟨l,ml⟩ := grp.reversible.toProbeSum.total M' u
  have rl := zr_add w rm rat ml
  obtain ⟨S,ll,_⟩ := am_total w (zr_axis w rl) l
  obtain ⟨s,bB⟩ := grp.reversible.toProbeSum.total b B
  obtain ⟨a,ea,trace⟩ := read
  have readZ : BPTrace Q e o K L i p Z T :=
    ⟨a,(ag_rows w am_refl am_refl (am_rev Zz)).mp ea,trace⟩
  obtain ⟨Y,_,line,onZ⟩ := third.2.2.1
  have BB := (bc_factor w kc lc hi hp pn en curve rz readZ Zt nt uu ru mu rv).mp ⟨Y,line,onZ⟩
  exact ⟨B,s,S,zr_add w rr (zr_mul w rm rat mu) rv,BB,bB,
    bc_step w two eZ xr Zt xx' hz' mm' uu mu ml ll rv bB,l,rl,ll⟩

#print axioms BCSecond
#print axioms bc_ratio
#print axioms bc_necessary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
