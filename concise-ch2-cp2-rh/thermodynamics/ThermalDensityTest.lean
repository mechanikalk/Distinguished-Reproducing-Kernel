import ThermalDensityGeometry
import ThermalDensityOrders
import ThermalDensitySharp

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

/-- The value read from the matched metric is characterized both by
    composition with one reference shell and by finite observations
    on either side. Every noncentral shell rejects the bare curvature. -/
theorem thermal_density_test (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (ref : ShellRow Q e o K L y k T A F i) (ni : ¬SameRow Q i o) (x : X) :
    ∃ h t d c j q R, ShellRow Q e o K L x h t d c j ∧ hs_read Q e o true e x e o q t ∧
      am_mul Q e o h j R ∧ ro_real_square Q e o R ∧ (SameRow Q R o ↔ SameRow Q x o) ∧
      am_mul Q e o d q j ∧ am_mul Q e o t R j ∧ am_mul Q e o h h c ∧ am_mul Q e o h c d ∧
      (∃ z, am_mul Q e o c c z ∧ am_mul Q e o h d z ∧ IntrinsicSum Q d R z ∧ am_mul Q e o z q R) ∧
      (∃ y p v b, rball Q e o y ∧ ap_value Q e o y y q ∧ L y y d ∧
        ap_value Q e o v v e ∧ ap_value Q e o v y o ∧
        TangentPair Q e o false y y y y p ∧ TangentPair Q e o false y y v v h ∧
        CurvatureTensor Q e o false y y y y v v b ∧ IntrinsicSum Q j b o ∧
        am_mul Q e o h p j ∧ am_mul Q e o c p R ∧
        ∀ l, am_mul Q e o t l h ↔ SameRow Q l c) ∧
      (∀ a, (∃ l J, am_mul Q e o t a l ∧ ShellOrders Q e o d c l A F i J) ↔ SameRow Q a R) ∧
      (∀ a, ro_real_square Q e o a →
        (ro_less Q e o R a ↔ ∃ H v, ShellSecant Q e o K L Y B h H v ∧ ro_less Q e o v a) ∧
        (ro_less Q e o a R ↔ ∃ H v, ShellSecant Q e o K L Y B H h v ∧ ro_less Q e o a v) ∧
        (SameRow Q a R ↔
          (∀ H v, ShellSecant Q e o K L Y B h H v → ro_less Q e o a v) ∧
          (∀ H v, ShellSecant Q e o K L Y B H h v → ro_less Q e o v a))) ∧
      (∃ H v, ShellSecant Q e o K L Y B h H v ∧ ro_less Q e o R v) ∧
      (¬SameRow Q x o → ∃ H v, ShellSecant Q e o K L Y B H h v ∧
        ro_less Q e o j v ∧ ro_less Q e o v R) := by
  obtain ⟨h,t,d,c,j,q,R,row,read,hj,nr,zr,dq,tr,hh,hc,fourth,metric⟩ :=
    thermal_density_geometry w k' l' x
  have sharp := fun a (na : ro_real_square Q e o a) =>
    thermal_density_sharp w k' l' two three eu sy rb row hj na
  obtain ⟨right,left⟩ := thermal_secant_sides w k' l' two three eu sy rb row hj
  refine ⟨h,t,d,c,j,q,R,row,read,hj,nr,zr,dq,tr,hh,hc,fourth,metric,
    thermal_density_orders w k' l' row hj ref ni,sharp,?_,?_⟩
  · obtain ⟨a,Re⟩ := (an_group w).reversible.toProbeSum.total R e
    obtain ⟨H,v,sec,_⟩ := (sharp a (ro_add w nr (ro_unit w).1 Re)).1.mp (roc_next w Re)
    exact ⟨H,v,sec,right H v sec⟩
  intro nx
  obtain ⟨nj,jr⟩ := thermal_density_gap w k' l' row hj nx
  obtain ⟨H,v,sec,jv⟩ := (sharp j nj).2.1.mp jr
  exact ⟨H,v,sec,jv,left H v sec⟩

#print axioms thermal_density_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
