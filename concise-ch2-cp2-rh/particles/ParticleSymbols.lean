import ParticleSpan
import ParticleNormalize
import ThermalReading

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Read the scale of the diagonal from both charts. Its
    reciprocal is the measured determinant. It normalizes the
    four recovered terms to a unit total, also at the origin. -/
theorem particle_symbols (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (hit : K x x z) :
    ∃ a b c d h q s m y B C D,
      ap_value Q e o x x a ∧ IntrinsicSum Q e a h ∧
      RayLaw Q e o (fun v u => K v x u) x e b c d ∧
      hs_read Q e o true e x e o q s ∧ IntrinsicSum Q q s e ∧
      am_mul Q e o h s e ∧ am_mul Q e o h q a ∧
      PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧
      ro_positive Q e o m ∧ am_mul Q e o z m e ∧
      rball Q e o y ∧ ap_value Q e o y y q ∧ L y y z ∧
      am_mul Q e o m b B ∧ am_mul Q e o m c C ∧ am_mul Q e o m d D ∧
      hs_cube Q e o s m ∧ hs_cube Q e o q D ∧
      (∃ u v i j, am_mul Q e o s s u ∧ am_mul Q e o q q v ∧
        am_mul Q e o q u i ∧ am_mul Q e o s v j ∧
        am_mul Q e o t i B ∧ am_mul Q e o t j C) ∧
      RayValue Q e o e m B C D e := by
  obtain ⟨a,h,_,q,s,m,_,y,xx,ea,_,_,_,read,qs,hs,sm,metric,response,pm,zm,
    ball,yy,_,ly,_⟩ := thermal_reading w kc lp hit
  obtain ⟨_,_,_,hq⟩ := (zonal_coordinate (sign:=true) w xx am_refl ea).mp read
  have ra := am_star_axis w (ro_self w (ro_diag w xx))
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨k,aa,_⟩ := am_total w ra a
  obtain ⟨d,ak,_⟩ := am_total w ra k
  obtain ⟨b,ta,_⟩ := am_total w rt a
  obtain ⟨c,tk,_⟩ := am_total w rt k
  have law := particle_column_law w kc two three xx aa ak ta tk
  obtain ⟨u,v,B,C,D,ss,qq,mb,mc,md,qD,⟨i,qu,ti⟩,⟨j,sv,tj⟩⟩ :=
    particle_normalize w aa ak ta tk hs hq sm
  have total := particle_ray_scale w (law e x z am_one_left hit)
    (am_one_right w (ad_axis w mb)) mb mc md (am_reverse w zm)
  exact ⟨a,b,c,d,h,q,s,m,y,B,C,D,xx,ea,law,read,qs,hs,hq,metric,response,pm,zm,
    ball,yy,ly,mb,mc,md,sm,qD,⟨u,v,i,j,ss,qq,qu,sv,ti,tj⟩,total⟩

#print axioms particle_symbols
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
