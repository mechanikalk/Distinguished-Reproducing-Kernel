import RHZonalFlux
import RHZonalLabel
import ThermalProjectionCensus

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

/-- Compare a single radial flux equation with the measured
    ranges of one and two projection reports. The response
    coefficient is arbitrary and need not be an axis point.
    The incoming coefficient must be nonblank to detect a stop. -/
theorem particle_census (w : rw_marked Q e o f M D₀ P) (cj : rc_count Q e o j) :
    ∃ k c l, IntrinsicSum Q j e k ∧ ProjectionCensus Q e o j k c ∧
      IntrinsicSum Q l e c ∧ ZLabel Q e o j l ∧ rc_count Q e o l ∧
      (∀ A B, ProjectionCensus Q e o j A B ↔ SameRow Q A k ∧ SameRow Q B c) ∧
      ZFlux Q e o l j k e o ∧
      (∀ z a, ¬ SameRow Q a o →
        (ZFlux Q e o z j k a o ↔ IntrinsicSum Q z e c)) ∧
      (∀ z, IntrinsicSum Q z e c ↔ SameRow Q z l) ∧
      ∀ z a b, ¬ SameRow Q a o → ZFlux Q e o z j k a b →
        (SameRow Q b o ↔ SameRow Q z l) := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨k,jk⟩ := add j e
  obtain ⟨n,kn⟩ := add k e
  have ck := rc_succ cj jk
  have rk := am_star_axis w (rc_self w ck)
  have rn := am_star_axis w (rc_self w (rc_succ ck kn))
  obtain ⟨l,jn,_⟩ := am_total w (am_star_axis w (rc_self w cj)) n
  have label : ZLabel Q e o j l := ⟨k,n,jk,kn,jn⟩
  have cl := zlabel_count w cj label
  obtain ⟨c,le⟩ := add l e
  have kk := zlabel_square w label jk le
  have census := fun A B => thermal_census_shape (A:=A) (B:=B) w cj (an_swap w jk) kk
  have single : ∀ z, IntrinsicSum Q z e c ↔ SameRow Q z l := fun z =>
    ⟨fun ze => g.cancel (an_swap w ze) (an_swap w le) am_refl,
     fun zl => (ag_rows w zl am_refl am_refl).mpr le⟩
  have last : ∀ z a, SameRow Q z l → ZFlux Q e o z j k a o := by
    intro z a zl
    have rz := am_star_axis w (rc_self w (count_move w cl (am_rev zl)))
    obtain ⟨v,kn',_⟩ := am_total w rk n
    exact (zflux_iff w cj rz).mpr
      ⟨n,l,o,o,v,jk,kn,jn,(rc_add_zero w am_refl).mpr zl,am_zero_left,
        kn',am_zero_right w (am_closed w kn' rn)⟩
  have stop : ∀ z a b, ¬ SameRow Q a o → ZFlux Q e o z j k a b →
      (SameRow Q b o ↔ SameRow Q z l) := by
    intro z a b live flux
    have rz : Aligned Q e z := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,za⟩ := flux
      exact ad_axis w za
    obtain ⟨r,t,q,u,v,_,kr,jr,zq,qa,kv,vb⟩ := (zflux_iff w cj rz).mp flux
    have tl := am_congr w jr jn am_refl (g.single kr kn)
    have nv := aq_live w kv (roc_live w cj jk) (roc_live w ck kr)
    constructor
    · intro bo
      have qo := ((am_zero w qa).mp ((am_zero w vb).mpr (.inr bo))).resolve_right live
      exact am_trans ((rc_add_zero w qo).mp zq) tl
    intro zl
    have qo := g.cancel zq ((rc_add_zero w am_refl).mpr (am_trans zl (am_rev tl))) am_refl
    exact ((am_zero w vb).mp ((am_zero w qa).mpr (.inl qo))).resolve_left nv
  exact ⟨k,c,l,jk,(census k c).mpr ⟨am_refl,am_refl⟩,le,label,cl,census,
    last l e am_refl,fun z a live =>
      ⟨fun flux => (single z).mpr ((stop z a o live flux).mp am_refl),
       fun ze => last z a ((single z).mp ze)⟩,single,stop⟩

#print axioms particle_census
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
