import ThermalBlankShell
import ThermalCutFamily

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Add a trial count ratio to the ratio at the retained peak.
    The denominator is the product of the two recovered denominators.
    The blank test sees the full shell cutoff, including equality. -/
theorem thermal_blank_cut (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u)
    {V' : X → Prop} (ca : rc_count Q e o a) (cm : rc_count Q e o m)
    (nm : ¬ SameRow Q m o) (atm : am_mul Q e o a T m)
    (tt : IntrinsicSum Q T T v) (vt : IntrinsicSum Q v t e)
    (one : ∀ q, SingleBlank Q e o L V' q ↔ SameRow Q q t)
    (classify : ∀ h q i, RadialCell Q e o h q i →
      ((¬ ∃ z, BlankOn Q e o L V' q z) ↔ ro_less Q e o q t) ∧
      (SplitBlank Q e o L V' q ↔ ro_less Q e o t q))
    (cc : rc_count Q e o c) (cd : rc_count Q e o d)
    (nc : ¬ SameRow Q c o) (nd : ¬ SameRow Q d o)
    (dd : IntrinsicSum Q d d j) (jc : ro_less Q e o j c) :
    ∃ Y q U H x b, am_mul Q e o c Y d ∧ IntrinsicSum Q Y Y q ∧
      IntrinsicSum Q T Y U ∧ IntrinsicSum Q U U H ∧
      am_mul Q e o a c x ∧ am_mul Q e o x U b ∧
      rc_count Q e o x ∧ rc_count Q e o b ∧ ro_positive Q e o x ∧ ro_positive Q e o b ∧
      ((¬ ∃ z, BlankOn Q e o L V' q z) ↔ ∃ Z, ShellTotal Q e o K L x b G W Z) ∧
      (SingleBlank Q e o L V' q ↔ SameRow Q H e) ∧
      (SplitBlank Q e o L V' q ↔ ro_less Q e o e H) ∧
      (SplitBlank Q e o L V' q → ∀ R, ChannelCoverage Q e o K L x b R →
        ChannelWindow Q e o K L x b G W R → ∀ g, ro_positive Q e o g →
          ∃ A, EmittedLoss Q e o K L x b R A ∧ ro_less Q e o g A) := by
  obtain ⟨Y,q,py,cy,_,yy,_,low,_⟩ := thermal_ratio_unit w cc cd nc nd dd
  obtain ⟨i,pi,qi⟩ := low.mp jc
  obtain ⟨_,_,cell⟩ := thermal_blank_shell w (ro_add w py.1 py.1 yy) pi qi
  obtain ⟨none,many⟩ := classify _ _ _ cell
  have pa : ro_positive Q e o a :=
    ⟨roc_nonnegative w ca,fun z => nm ((am_zero w atm).mpr (.inl z))⟩
  have pc : ro_positive Q e o c := ⟨roc_nonnegative w cc,nc⟩
  obtain ⟨x,ac,_⟩ := am_total w (ad_axis w atm) c
  obtain ⟨y,prod,_⟩ := am_total w (ad_axis w cy) m
  obtain ⟨z,ad,_⟩ := am_total w (ad_axis w atm) d
  have xt := am_compose w (aq_comm w ac (ad_axis w cy)) atm prod
  have xy := am_compose w ac cy ad
  obtain ⟨l,ty⟩ := (an_group w).reversible.toProbeSum.total T Y
  obtain ⟨b,xb,_⟩ := am_total w (ad_axis w xt) l
  have yz := ag_distrib w ty xt xy xb
  have cx := count_mul w ca cc ac
  have cb := count_add w (count_mul w cc cm prod) (count_mul w ca cd ad) yz
  have px := ro_times w pa pc ac
  have pb := ro_rise w (roc_nonnegative w (count_mul w cc cm prod))
    (ro_times w pa ⟨roc_nonnegative w cd,nd⟩ ad) yz
  obtain ⟨_,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  obtain ⟨U,H,_,xu,unique,uu,_,_,_,cut,_,_,_,rise⟩ :=
    thermal_cut_family w k' l' cx cb px.2 pb.2 bb two three eu sg rw
  have tu := (ag_rows w am_refl am_refl ((unique l).mp xb)).mp ty
  have vq := raq_medial w tu tu tt yy uu
  have eq : SameRow Q q t ↔ SameRow Q H e :=
    ⟨fun qt => (an_group w).single ((ag_rows w am_refl qt am_refl).mp vq) vt,
     fun he => (an_group w).cancel ((ag_rows w am_refl am_refl he).mp vq) vt am_refl⟩
  have split := many.trans (thermal_translate w vt vq)
  exact ⟨Y,q,U,H,x,b,cy,yy,tu,uu,ac,xu,cx,cb,px,pb,
    (none.trans (thermal_translate w vq vt)).trans cut.symm,(one q).trans eq,split,
    fun twoRows => rise (split.mp twoRows)⟩

#print axioms thermal_blank_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
