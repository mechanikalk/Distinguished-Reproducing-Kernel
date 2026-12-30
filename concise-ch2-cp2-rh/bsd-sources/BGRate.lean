import BGSource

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- The signed intercept quotient is exactly the difference between
    the anchor slope and the tangent slope. Its square measures the
    output distance. Its sum with the tangent slope supplies the
    second square at the output, for the actual anchor slope m. -/
theorem bg_rate (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (src : BGSource Q e o c x U z) (xr : IntrinsicSum Q x n r)
    (mr : am_mul Q e o m r U) (zt : IntrinsicSum Q z n t) :
    ∃ h u l v, ZRational Q e o u ∧ am_mul Q e o u u t ∧ IntrinsicSum Q h u m ∧
      BPContact Q e o h x U ∧ IntrinsicSum Q x x l ∧ IntrinsicSum Q l z v ∧
      am_mul Q e o h h v ∧
      ∀ b T R, IntrinsicSum Q e b z → BPTrace Q e o K L i p z T → ¬ SameRow Q t o →
        am_mul Q e o m m R →
        ∃ B H, am_mul Q e o B B T ∧ IntrinsicSum Q b B H ∧ IntrinsicSum Q H H R := by
  have grp := an_group w
  have one := zr_whole w (.inl (count_one w))
  have live := bg_live w curve.1 src
  obtain ⟨⟨rx,rU,pt⟩,h',_,_,tan,xx',lz',sq'⟩ := src
  obtain ⟨h,d,Z,rh,rd,rZ,line,hit,third,uniq,_⟩ :=
    (bp_double w kc lc hi hp pn two en curve rx rU pt).2.mpr live
  obtain ⟨l,v,xx,lZ,hh⟩ := third.1
  have eq := uniq h' tan
  have Zz := grp.cancel ((ag_rows w (grp.single xx xx') am_refl am_refl).mp lZ)
    lz' (am_congr w hh sq' eq eq)
  have Zt := (ag_rows w (am_rev Zz) am_refl am_refl).mp zt
  have rr := zr_add w rx (zr_add w one one two) xr
  have nr := fun ro => live ((bp_blank w curve rx pt xr).mpr ro)
  obtain ⟨A,aa,_⟩ := am_total w (zr_axis w rr) r
  obtain ⟨k,dd,_⟩ := am_total w (zr_axis w rd) d
  have prod := (third.2.1 r r t A k xr xr Zt aa).mpr dd
  obtain ⟨u,rat,ru,uu⟩ := bc_ratio w rr rd nr aa prod dd
  obtain ⟨_,_,xr',hr',add⟩ := line
  have hr := am_move w hr' am_refl (grp.single xr' xr) am_refl
  obtain ⟨p',hu⟩ := grp.reversible.toProbeSum.total h u
  obtain ⟨_,pr,_⟩ := am_total w (zr_axis w (zr_add w rh rat hu)) r
  have same := grp.single (ad_right w grp hu hr (aq_comm w ru (ad_axis w uu)) pr) add
  have hm := (ag_rows w am_refl am_refl
    (ho_cancel w nr (am_move w pr am_refl am_refl same) mr)).mp hu
  refine ⟨h,u,l,v,rat,uu,hm,hit,xx,(ag_rows w am_refl Zz am_refl).mp lZ,hh,?_⟩
  intro b T R eb read nt mm
  have eZ := (ag_rows w am_refl am_refl (am_rev Zz)).mp eb
  obtain ⟨a,ea,trace⟩ := read
  have atZ : BPTrace Q e o K L i p Z T :=
    ⟨a,(ag_rows w am_refl am_refl (am_rev Zz)).mp ea,trace⟩
  obtain ⟨j,hU,_⟩ := am_total w (zr_axis w rh) u
  obtain ⟨B,rj⟩ := grp.reversible.toProbeSum.total r j
  obtain ⟨H,bB⟩ := grp.reversible.toProbeSum.total b B
  obtain ⟨Y,_,onLine,onZ⟩ := third.2.2.1
  have BB := (bc_factor w kc lc hi hp pn en curve rZ atZ Zt nt uu ru hU rj).mp
    ⟨Y,onLine,onZ⟩
  exact ⟨B,H,BB,bB,bc_step w two eZ xr Zt xx lZ hh uu hU hm mm rj bB⟩

#print axioms bg_rate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
