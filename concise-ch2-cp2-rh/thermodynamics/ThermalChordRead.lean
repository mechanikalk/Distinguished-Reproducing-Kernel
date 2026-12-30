import ThermalRawChord
import ThermalPartitionJoint
import ThermalCoupledEnergy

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

/-- Convert the raw energy at one end to the two radius readings. -/
theorem thermal_chord_energy (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (four : am_mul Q e o r r c)
    (geo : ModeGeometry Q e o K L r s T x W p q A G N)
    (re : IntrinsicSum Q r A E) (te : am_mul Q e o T E U) :
    ∃ a h, am_mul Q e o r A a ∧ IntrinsicSum Q a q h ∧ am_mul Q e o c U h := by
  obtain ⟨ep,eq,pq,_⟩ := thermal_geometry_read w geo
  have xw := raq_medial w two pq ep eq re
  obtain ⟨a,ra,_⟩ := am_total w (ad_axis w four) A
  obtain ⟨h,cu,_⟩ := am_total w (am_closed w four (ad_axis w four)) U
  exact ⟨a,h,ra,thermal_mode_raw_identity w three four geo xw te cu ra,cu⟩

/-- At any two positive scalar temperatures, the same report has
    energy change J and a band with endpoints J/T, J/S. Every other
    report has the same energy change and overlaps this band. -/
theorem thermal_chord_read (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (four : am_mul Q e o r r c)
    (hot : ModeGeometry Q e o K L r s T x W p q A G N)
    (cold : ModeGeometry Q e o K L r s S y z i j B H R)
    (pt : ro_positive Q e o T) (ps : ro_positive Q e o S) (lt : ro_less Q e o S T) :
    ∃ d Y E I U V J l u, IntrinsicSum Q B d A ∧ am_mul Q e o Y H G ∧
      IntrinsicSum Q r A E ∧ IntrinsicSum Q r B I ∧ am_mul Q e o T E U ∧
      am_mul Q e o S I V ∧ IntrinsicSum Q V J U ∧ ro_positive Q e o J ∧
      EntropyBand Q e o d Y l u ∧ RawChord Q e o r c q A G j B H J l u ∧
      ro_positive Q e o l ∧ ro_positive Q e o u ∧
      am_mul Q e o T l J ∧ am_mul Q e o S u J ∧
      ∀ J' a b, RawChord Q e o r c q A G j B H J' a b →
        SameRow Q J J' ∧ RadialLe Q e o l b ∧ RadialLe Q e o a u := by
  obtain ⟨pq,⟨_,ph,qh⟩,_⟩ := thermal_outer_mode w two three hot pt
  obtain ⟨pj,⟨_,pk,jk⟩,_⟩ := thermal_outer_mode w two three cold ps
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pc := ro_times w pr pr four
  have pH := ro_times w (ro_rise w pj.1 pk jk) pj (thermal_geometry_read w cold).2.2.2.1
  obtain ⟨_,d,_,_,_,Y,E,I,U,V,J,_,_,l,u,_,_,_,_,_,_,_,_,_,
    _,_,bd,_,_,_,_,_,yh,_,re,ri,te,si,vj,positive,_,_,_,band,tl,su,_⟩ :=
    thermal_partition_joint w kc lp two three (ro_unit w) hot cold pt ps
      (ro_rise w pq.1 ph qh) pq am_one_left am_one_left lt
  obtain ⟨a,h,ra,aq,cu⟩ := thermal_chord_energy w two three four hot re te
  obtain ⟨b,k,rb,bj,cv⟩ := thermal_chord_energy w two three four cold ri si
  obtain ⟨t,cj,_⟩ := am_total w (ad_axis w cu) J
  have read : RawChord Q e o r c q A G j B H J l u :=
    ⟨d,Y,a,b,h,k,t,bd,yh,ra,rb,aq,bj,cj,ag_distrib w vj cv cj cu,band⟩
  have pl := (ro_pos_iff w).mpr ((ro_dilate w pt (am_zero_right w (ad_axis w tl)) tl).mpr
    ((ro_pos_iff w).mp positive))
  have pu := (ro_pos_iff w).mpr ((ro_dilate w ps (am_zero_right w (ad_axis w su)) su).mpr
    ((ro_pos_iff w).mp positive))
  exact ⟨d,Y,E,I,U,V,J,l,u,bd,yh,re,ri,te,si,vj,positive,band,read,pl,pu,tl,su,
    fun _ _ _ => thermal_chord_overlap w pc pH read⟩

#print axioms thermal_chord_energy
#print axioms thermal_chord_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
