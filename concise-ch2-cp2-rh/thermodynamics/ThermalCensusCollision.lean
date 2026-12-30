import ThermalPartnerProjection
import ThermalRetainedPeak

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

/-- The matched diagonal is constant over the sphere even when its
    projection readings differ. -/
theorem thermal_projection_diagonal (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xx : ap_value Q e o x x m) (kd : K x x d)
    (em : IntrinsicSum Q e m h) (qt : IntrinsicSum Q q t e)
    (ht : am_mul Q e o h t e) (zz : ap_value Q e o z z q) : L z z d := by
  obtain ⟨_,_,_,_,p,a,_,_,xr,er,_,_,_,_,_,hp,pa,_,_,_,da,_⟩ := thermal_reading w kc lp kd
  have eq := (an_group w).single ((ag_rows w am_refl (ap_unique w xr xx) am_refl).mp er) em
  have ph := ro_rise w (ro_diag w xx) (ro_unit w) (an_swap w em)
  have pt := (am_cancel w ph.2 (am_move w hp eq am_refl am_refl) ht).mpr am_refl
  have sh := (shell_equations (p:=e) w zz).2.mpr
    ((ag_rows w pt am_refl am_refl).mpr (an_swap w qt))
  exact (lp z z d).mpr ((hs_partner w).mpr ⟨p,a,sh,pa,.inr (am_reverse w da)⟩)

/-- An ordered report admits the next peak exactly when its two
    readings agree. Existence of a cell with that output suffices. -/
theorem thermal_census_collision (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (peak : RadiusPeak Q e o U' x m)
    (kd : K x x d) (em : IntrinsicSum Q e m h)
    (qt : IntrinsicSum Q q t e) (ht : am_mul Q e o h t e)
    (same : ∀ y z, MatchedRows Q e o K L U' y → MatchedRows Q e o K L U' z →
      L y z d → SameRow Q y z)
    (cells : ∀ a b, ShellReports Q e o m a b ↔ rc_count Q e o a ∧ rc_count Q e o b ∧
      ∃ y z g, PartnerProjection Q e o K L U' q t y a ∧ PartnerProjection Q e o K L U' q t z b ∧
        L y z g ∧ RetainedRows Q e o K L U' g) :
    ∀ a b, ShellReports Q e o m a b →
      ((∃ y z, PartnerProjection Q e o K L U' q t y a ∧
        PartnerProjection Q e o K L U' q t z b ∧ L y z d) ↔ SameRow Q a b) := by
  intro a b pair
  constructor
  · rintro ⟨y,z,⟨my,_,p,A,yp,pp,ta⟩,⟨mz,_,r,B,zr,rr,tb⟩,hit⟩
    have yz := same y z my mz hit
    have pr := ap_unique w (ap_compat w yp yz am_refl am_refl) zr
    have eq := ap_unique w (ap_compat w pp pr pr am_refl) rr
    have nt : ¬ SameRow Q t o := fun no => am_one_live w ((am_zero w ht).mpr (.inr no))
    exact (am_cancel w nt ta tb).mpr eq
  intro ab
  obtain ⟨_,_,y,_,_,left,_⟩ := (cells a b).mp pair
  obtain ⟨my,yy,p,A,yp,pp,ta⟩ := left
  exact ⟨y,y,⟨my,yy,p,A,yp,pp,ta⟩,⟨my,yy,p,A,yp,pp,am_move w ta am_refl ab am_refl⟩,
    thermal_projection_diagonal w kc lp peak.2.1 kd em qt ht yy⟩

#print axioms thermal_projection_diagonal
#print axioms thermal_census_collision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
