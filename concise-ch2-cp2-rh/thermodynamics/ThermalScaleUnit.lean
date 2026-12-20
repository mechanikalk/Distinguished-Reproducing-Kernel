import ThermalScaleRead
import ThermalScaleAnchor
import ThermalScaleCommute
import ThermalCensusGap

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

/-- The reference form diagonal is the double of the unit. Its
    product with itself has squared radius equal to the triple.
    Both transfer coefficients differ from the unit. -/
theorem thermal_scale_unit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (rr : am_mul Q e o r r c) (rc : am_mul Q e o r c d) :
    IntrinsicSum Q e s c ∧ ro_less Q e o s c ∧ ro_less Q e o c d ∧
    (¬ SameRow Q d e) ∧ (¬ SameRow Q c e) := by
  have plus := ad_right w (an_group w) two am_one_left am_one_left rr
  have es := az_rotate w two (an_swap w three) plus
  have sc : ro_less Q e o s c := ⟨e,ro_unit w,an_swap w es⟩
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have ec : ro_less Q e o e c := ⟨s,ps,es⟩
  have cd : ro_less Q e o c d :=
    ⟨c,ro_times w pr pr rr,ad_right w (an_group w) two am_one_left am_one_left rc⟩
  exact ⟨es,sc,cd,fun de => ro_strict w (ro_trans w ec cd) (am_rev de),
    fun ce => ro_strict w ec (am_rev ce)⟩

/-- The unit shell and its self-composition realize the two
    comparisons at every choice of representatives of the totals. -/
theorem thermal_scale_anchor_at (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (ra : am_mul Q e o r a e) (sb : am_mul Q e o s b a)
    (xx : ap_value Q e o x x e) (row : ShellRow Q e o K L x r p d c j)
    (first : StepLoss Q e o d c Y B A F)
    (one : PartitionTally Q e o e T U) (next : PartitionTally Q e o s V W) :
    ScaleAnchor Q e o s d c j T U V W A F a b := by
  obtain ⟨_,rr,rc,_⟩ := thermal_coefficients w kc lp row
  have es := (thermal_scale_unit w two three rr rc).1
  obtain ⟨_,_,ea,eb,ti,al⟩ := thermal_census_prefix w kc lp two three eu sy rb ra sb
    ((thermal_tally_iff w kc lp).mp one) x r p d c j A F xx row first
  obtain ⟨_,_,_,_,_,_,_,_,cf,sa,fp,vq,da,jf,sb',zr,at',gs⟩ :=
    thermal_scaled_tally w kc lp two three eu sy rb ra sb row row first first rr es next
  exact ⟨_,_,_,_,_,_,_,(ag_rows w am_refl (am_congr w ea am_one_left am_refl am_refl)
    am_refl).mp ti,(ag_rows w am_refl (am_congr w eb am_one_left am_refl am_refl)
    am_refl).mp al,cf,sa,fp,vq,da,jf,sb',zr,_,at',gs⟩

/-- Compare a trial at an arbitrary shell to any reference that
    passes both count tests. The trial and reference have no
    prescribed signs, formulas, or dependence on the shell. -/
def TallyReading (Q : X → X → Prop) (e o s d c j T U V W E C J G N : X) : Prop :=
  ∃ A F a b, ScaleAnchor Q e o s d c j T U V W A F a b ∧ ScaleCommute Q e o d c j A F E C J G N

/-- Selection on arbitrary measured shells, including ones for which
    there is no count resolution. Only the reference needs a tally. -/
theorem thermal_tally_reading (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (rr : am_mul Q e o r r c) (rc : am_mul Q e o r c d)
    (cj : IntrinsicSum Q c j d) (CJ : IntrinsicSum Q C J E)
    (first : StepLoss Q e o d c Y B A F) (second : StepLoss Q e o E C Y B G N)
    (ref : ScaleAnchor Q e o s d c j T U V W A F a b) :
    TallyReading Q e o s d c j T U V W E C J x y ↔ StepLoss Q e o E C Y B x y := by
  obtain ⟨_,sc,cd,nd,nc⟩ := thermal_scale_unit w two three rr rc
  refine ⟨?_,fun loss => ⟨A,F,a,b,ref,thermal_scale_commute w cj CJ first loss⟩⟩
  rintro ⟨g,n,i,l,trial,test⟩
  obtain ⟨ag,fn,_⟩ := thermal_scale_anchor_unique w sc cd ref trial
  obtain ⟨gx,ny⟩ := thermal_scale_commute_unique w nd nc ag fn
    (thermal_scale_commute w cj CJ first second) test
  obtain ⟨p,q,z,ey,cb,qf,af,pz⟩ := second
  exact ⟨p,q,z,ey,cb,(ag_rows w am_refl ny am_refl).mp qf,(ag_rows w gx ny am_refl).mp af,pz⟩

#print axioms thermal_scale_unit
#print axioms thermal_scale_anchor_at
#print axioms TallyReading
#print axioms thermal_tally_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
