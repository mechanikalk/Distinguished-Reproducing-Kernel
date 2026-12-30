import ThermalScaleUnit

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

/-- The two counts and the two orders determine the same interval
    as measuring a quotient shell and transporting it. Neither
    endpoint needs to belong to the count grid. -/
theorem thermal_tally_interval (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (rr : am_mul Q e o r r c) (rc : am_mul Q e o r c d) (cj : IntrinsicSum Q c j d)
    (first : StepLoss Q e o d c Y B A F) (ref : ScaleAnchor Q e o s d c j T U V W A F a b)
    {E' C' J' : X} (left : ShellRow Q e o K L x h p E C J)
    (right : ShellRow Q e o K L y H q E' C' J') (lt : ro_less Q e o h H) :
    (∃ g, ro_positive Q e o g ∧ ShellWeight Q e o K L Y B h E J H g ∧
      ∀ v, ShellWeight Q e o K L Y B h E J H v ↔ SameRow Q v g) ∧
    ∀ g, ShellWeight Q e o K L Y B h E J H g ↔
      ∃ G N I R, TallyReading Q e o s d c j T U V W E C J G N ∧
        TallyReading Q e o s d c j T U V W E' C' J' I R ∧ IntrinsicSum Q G g I := by
  obtain ⟨_,G,N,_,low,single,_⟩ := thermal_raw_shell w kc lp two three eu sy rb left
  obtain ⟨_,I,R,_,high,only,_⟩ := thermal_raw_shell w kc lp two three eu sy rb right
  have le := fun v z => thermal_tally_reading (x:=v) (y:=z) w two three rr rc cj
    (thermal_coefficients w kc lp left).2.2.2 first low ref
  have ri := fun v z => thermal_tally_reading (x:=v) (y:=z) w two three rr rc cj
    (thermal_coefficients w kc lp right).2.2.2 first high ref
  obtain ⟨ex,read⟩ := thermal_weight_iff w kc lp two three eu sy rb left right low high lt
  refine ⟨ex,?_⟩
  intro g
  refine (read g).trans ⟨fun gg => ⟨G,N,I,R,(le _ _).mpr low,(ri _ _).mpr high,gg⟩,?_⟩
  rintro ⟨a',b',c',d',l,r',ag⟩
  exact (ag_rows w (single _ _ ((le _ _).mp l)).1 am_refl
    (only _ _ ((ri _ _).mp r')).1).mp ag

/-- The reference also recovers the two signed coefficients of the
    independent width test. No restriction on trial totals is used. -/
theorem thermal_tally_totals (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (rr : am_mul Q e o r r c) (rc : am_mul Q e o r c d)
    (first : StepLoss Q e o d c Y B A F)
    (ref : ScaleAnchor Q e o s d c j T U V W A F a b) :
    (∃ G N i l, ScaleAnchor Q e o s d c j T U V W G N i l ∧ StepLoss Q e o d c y z G N) ↔
      SameRow Q y Y ∧ SameRow Q z B := by
  obtain ⟨_,sc,cd,nd,nc⟩ := thermal_scale_unit w two three rr rc
  constructor
  · rintro ⟨G,N,i,l,test,trial⟩
    obtain ⟨ga,nf,_⟩ := thermal_scale_anchor_unique w sc cd test ref
    exact thermal_scale_totals_unique w nd nc ga nf trial first
  rintro ⟨yy,zb⟩
  obtain ⟨p,q,g,dy,cb,qf,af,pg⟩ := first
  exact ⟨A,F,a,b,ref,p,q,g,am_move w dy am_refl (am_rev yy) am_refl,
    am_move w cb am_refl (am_rev zb) am_refl,(ag_rows w am_refl am_refl zb).mpr qf,
    af,(ag_rows w am_refl am_refl yy).mpr pg⟩

#print axioms thermal_tally_interval
#print axioms thermal_tally_totals
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
