import ThermalPrecision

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

/-- If a scalar reading splits across all measured products, testing
    it against the two direct readings is equivalent to testing it
    against every finite subdivision. This is a comparison of tests,
    with no existence requirement on the competing relation. -/
theorem thermal_scalar_test (w : rw_marked Q e o f M D P) (F : X → X → Prop)
    (split : ∀ h k H x, (∃ y, hs_pair Q e o true e y e y h) →
      (∃ y, hs_pair Q e o true e y e y k) → am_mul Q e o h k H → F H x →
      ∃ a b, F h a ∧ F k b ∧ IntrinsicSum Q a b x) :
    (∀ H q r x, RadialCell Q e o H q r → F H x →
      RadialLe Q e o q x ∧ RadialLe Q e o x r) ↔
    ∀ H l u x, RadialBand Q e o H l u → F H x →
      RadialLe Q e o l x ∧ RadialLe Q e o x u := by
  constructor
  · intro direct H l u x band fx
    refine thermal_band_induct band (fun h a b => ∀ v, F h v →
      RadialLe Q e o a v ∧ RadialLe Q e o v b) ?_ ?_ x fx
    · intro h q r a b cell lo hi v fv
      obtain ⟨left,right⟩ := direct h q r v cell fv
      exact ⟨thermal_le_trans w lo left,thermal_le_trans w right hi⟩
    intro h k H' a b c d i j p ih t ik prod ac bd v fv
    obtain ⟨_,_,⟨X',_,hx,_⟩,_⟩ := thermal_band_edges w p
    obtain ⟨_,_,⟨Y',_,ky,_⟩,_⟩ := thermal_band_edges w t
    obtain ⟨s,z,fs,fz,sz⟩ := split h k H' v ⟨X',hx⟩ ⟨Y',ky⟩ prod fv
    exact ⟨thermal_le_add w (ih s fs).1 (ik z fz).1 ac sz,
      thermal_le_add w (ih s fs).2 (ik z fz).2 sz bd⟩
  exact fun all _ _ _ _ cell => all _ _ _ _ (thermal_band_point w cell)

/-- Two values passing all interval tests agree at every attained
    precision. The difference can have either sign. -/
theorem thermal_close (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (xd : IntrinsicSum Q x d y) (md : am_mul Q e o m d p)
    (xx : ∀ l u, EntropyBand Q e o A N l u → RadialLe Q e o l x)
    (yy : ∀ l u, EntropyBand Q e o A N l u → RadialLe Q e o y u)
    (prec : ∃ l u z v, EntropyBand Q e o A N l u ∧ IntrinsicSum Q l z u ∧
      am_mul Q e o m z v ∧ ro_less Q e o v e) : ro_less Q e o p e := by
  obtain ⟨l,u,z,v,band,lz,mz,ve⟩ := prec
  obtain ⟨i,ld⟩ := (an_group w).reversible.toProbeSum.total l d
  have iy := thermal_le_add w (xx l u band) (thermal_le_same w am_refl) ld xd
  have dz := thermal_le_cancel w ld lz (thermal_le_trans w iy (yy l u band))
  exact thermal_le_lt w (thermal_le_scale w (roc_nonnegative w cm) dz md mz) ve

#print axioms thermal_scalar_test
#print axioms thermal_close
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
