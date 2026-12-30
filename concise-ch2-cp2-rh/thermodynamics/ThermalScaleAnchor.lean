import ThermalMeanOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- Compare the single and pair totals at the unit shell and at its
    product with itself. The differences a and b on the first prefix
    are repeated over the length l of the second prefix. Neither
    difference has a prescribed sign or value. -/
def ScaleAnchor (Q : X → X → Prop) (e o l d c j T U V W A F a b : X) : Prop :=
  ∃ p q i z r s t, IntrinsicSum Q T a F ∧ IntrinsicSum Q A b U ∧
    am_mul Q e o c F p ∧ am_mul Q e o l a q ∧ IntrinsicSum Q F p i ∧
    IntrinsicSum Q V q i ∧ am_mul Q e o d A z ∧ am_mul Q e o j F r ∧
    am_mul Q e o l b s ∧ IntrinsicSum Q z r t ∧
    ∃ g, IntrinsicSum Q A t g ∧ IntrinsicSum Q g s W

/-- If the first report changes by m, the repeated discrepancy
    changes by l times m. The product changes by m plus c times m.
    Agreement forces m to vanish even for arbitrary vector trials. -/
theorem thermal_scale_anchor_cancel (w : rw_marked Q e o f M D P)
    (lc : ro_less Q e o l c) (lm : am_mul Q e o l m u) (cm : am_mul Q e o c m v)
    (nm : IntrinsicSum Q N m F) (pv : IntrinsicSum Q p v q)
    (np : IntrinsicSum Q N p i) (fq : IntrinsicSum Q F q j)
    (iu : IntrinsicSum Q i u j) : SameRow Q m o := by
  obtain ⟨a,mv⟩ := (an_group w).reversible.toProbeSum.total m v
  have au := (an_group w).cancel (raq_medial w nm pv np mv fq) iu am_refl
  have vm := an_swap w ((ag_rows w am_refl am_refl au).mp mv)
  obtain ⟨g,pg,lg⟩ := lc
  obtain ⟨h,ge⟩ := (an_group w).reversible.toProbeSum.total g e
  have ph := ro_rise w pg.1 (ro_unit w) ge
  obtain ⟨_,gm,_⟩ := am_total w (am_star_axis w (ro_self w pg.1)) m
  obtain ⟨_,hm,_⟩ := am_total w (am_star_axis w (ro_self w ph.1)) m
  have uv := ad_right w (an_group w) lg lm gm cm
  have uz := az_rotate w uv (ad_right w (an_group w) ge gm am_one_left hm) vm
  have zo := (an_group w).cancel uz ((rc_add_zero w am_refl).mpr am_refl) am_refl
  exact ((am_zero w hm).mp zo).resolve_left ph.2

/-- The single totals first force the lower reading. The mixed
    contribution is then the same for both trials, so the pair
    totals force the upper reading by the very same argument. -/
theorem thermal_scale_anchor_unique (w : rw_marked Q e o f M D P)
    (lc : ro_less Q e o l c) (cd : ro_less Q e o c d)
    (first : ScaleAnchor Q e o l d c j T U V W A F a b)
    (last : ScaleAnchor Q e o l d c j T U V W G N x y) :
    SameRow Q A G ∧ SameRow Q F N ∧ SameRow Q a x ∧ SameRow Q b y := by
  obtain ⟨p,q,i,z,r,s,t,ta,ab,cf,la,fp,vq,da,jf,lb,zr,g,at',gs⟩ := first
  obtain ⟨p',q',i',z',r',s',t',tx,gy,cn,lx,np,vq',dg,jn,ly,zr',g',gt,gs'⟩ := last
  obtain ⟨m,xm⟩ := (an_group w).reversible.onto x a
  have nm := thermal_regroup w tx xm ta
  obtain ⟨_,lm,_⟩ := am_total w (ad_axis w la) m
  obtain ⟨_,cm,_⟩ := am_total w (ad_axis w cf) m
  have mo := thermal_scale_anchor_cancel w lc lm cm nm (ag_distrib w nm cn cm cf)
    np fp (thermal_regroup w vq' (ag_distrib w xm lx lm la) vq)
  have fn := am_rev ((rc_add_zero w mo).mp nm)
  have rr := am_congr w jf jn am_refl fn
  obtain ⟨n,gn⟩ := (an_group w).reversible.onto G A
  have bn := az_difference w ab gy gn
  obtain ⟨_,ln,_⟩ := am_total w (ad_axis w lb) n
  obtain ⟨_,dn,_⟩ := am_total w (ad_axis w da) n
  have tv := thermal_regroup w (an_swap w zr') (ag_distrib w gn dg dn da)
    ((ag_rows w rr am_refl am_refl).mp (an_swap w zr))
  have gu := az_difference w (an_swap w gs') (an_swap w gs) (ag_distrib w bn lb ln ly)
  have no := thermal_scale_anchor_cancel w (ro_trans w lc cd) ln dn gn tv gt at' gu
  exact ⟨am_rev ((rc_add_zero w no).mp gn),fn,am_rev ((rc_add_zero w mo).mp xm),
    (rc_add_zero w no).mp bn⟩

#print axioms ScaleAnchor
#print axioms thermal_scale_anchor_cancel
#print axioms thermal_scale_anchor_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
