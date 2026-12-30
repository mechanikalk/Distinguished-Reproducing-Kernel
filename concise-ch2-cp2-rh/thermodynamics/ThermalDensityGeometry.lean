import ThermalDensityFacts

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

/-- The compact fourth power and two actual metric readings at
    the matched ball point give the same number. The inverse spread
    comparison t*l=h fixes the coefficient of the radial reading. -/
theorem thermal_density_geometry (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x : X) :
    ∃ h t d c j q R, ShellRow Q e o K L x h t d c j ∧ hs_read Q e o true e x e o q t ∧
      am_mul Q e o h j R ∧ ro_real_square Q e o R ∧ (SameRow Q R o ↔ SameRow Q x o) ∧
      am_mul Q e o d q j ∧ am_mul Q e o t R j ∧ am_mul Q e o h h c ∧ am_mul Q e o h c d ∧
      (∃ z, am_mul Q e o c c z ∧ am_mul Q e o h d z ∧ IntrinsicSum Q d R z ∧ am_mul Q e o z q R) ∧
      (∃ y p v b, rball Q e o y ∧ ap_value Q e o y y q ∧ L y y d ∧
        ap_value Q e o v v e ∧ ap_value Q e o v y o ∧
        TangentPair Q e o false y y y y p ∧ TangentPair Q e o false y y v v h ∧
        CurvatureTensor Q e o false y y y y v v b ∧ IntrinsicSum Q j b o ∧
        am_mul Q e o h p j ∧ am_mul Q e o c p R ∧
        ∀ l, am_mul Q e o t l h ↔ SameRow Q l c) := by
  obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 x
  obtain ⟨r,h,c,q,t,_,j,y,xx,er,hh,hc,_,read,_,ht,_,_,_,_,_,ball,yy,_,ly,_,_,_,_,_,
    _,_,_,_,_,⟨p,_,hp,law,curve⟩,_⟩ := thermal_reading w k' l' kd
  have rc := am_closed w hh (ad_axis w hh)
  have dt := am_compose w (aq_comm w hc rc) ht (am_one_right w rc)
  have row : ShellRow Q e o K L x h t d c j :=
    ⟨(shell_equations (m:=o) w xx).1.mpr er,⟨q,read⟩,kd,dt,(curve j).mpr am_refl⟩
  obtain ⟨R,hj,_⟩ := am_total w (ad_axis w hh) j
  obtain ⟨_,_,nr,dq,tr,zr,fourth⟩ := thermal_density_facts w k' l' row read hj
  obtain ⟨v,vv,vy⟩ := thermal_normal w y
  obtain ⟨rad,trans,component⟩ := law y v ly vv vy
  obtain ⟨b,jb⟩ := (an_group w).reversible.onto j o
  have tc := aq_comm w (am_compose w hh ht (am_one_right w (ad_axis w hh)))
    (ad_axis w (am_reverse w ht))
  have nt := (inverse_positive w (compact_positive w row.1) ht).2
  exact ⟨h,t,d,c,j,q,R,row,read,hj,nr,zr,dq,tr,hh,hc,fourth,
    y,p,v,b,ball,yy,ly,vv,vy,rad,trans,(component b).mpr jb,jb,hp,am_compose w hh hp hj,
    fun _ => ⟨fun tl => (am_cancel w nt tl tc).mpr am_refl,
      fun eq => am_move w tc am_refl (am_rev eq) am_refl⟩⟩

#print axioms thermal_density_geometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
