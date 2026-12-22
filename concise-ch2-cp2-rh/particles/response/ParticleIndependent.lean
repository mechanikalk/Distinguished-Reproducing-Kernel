import ParticleRoots
import ParticleBlend
import ParticleDegreeRow
import ParticleSpectrum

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

/-- It suffices that the combination vanish at one point of
    each observed order shell. No relation between the choices
    of points or their coordinates is required. -/
theorem particle_independent (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (zero : ∀ a, SectionOrder Q e o K a → ∃ x q s m B C D,
      DegreeRow Q e o K x a q s m B C D ∧ Blend Q e o m B C D I J N W o) :
    SameRow Q I o ∧ SameRow Q J o ∧ SameRow Q N o ∧ SameRow Q W o := by
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨Y,tJ,_⟩ := am_total w rt J
  obtain ⟨Z,tN,_⟩ := am_total w rt N
  have test : ∀ a, (SameRow Q a o ∨ SameRow Q a e ∨ SameRow Q a r ∨ SameRow Q a t) →
      RayValue Q e o a I Y Z W o := by
    intro a deg
    obtain ⟨_,_,_,_,_,_,_,row,hit⟩ := zero a ((particle_spectrum w kc two three).mpr deg)
    obtain ⟨_,_,_,_,aa,au,ta,tu,mb,mc,mv,nm,_⟩ := particle_row_terms w kc lp two three row
    obtain ⟨p,read,mp⟩ := (particle_weighted_ray w aa au ta tu mb mc mv tJ tN).mp hit
    have po := ((am_zero w mp).mp am_refl).resolve_left nm
    obtain ⟨u,v,g,h,i,j,ss,uc,ud,iv,yg,ah,hj⟩ := read
    exact ⟨u,v,g,h,i,j,ss,uc,ud,iv,yg,ah,(ag_rows w am_refl am_refl po).mp hj⟩
  have cr := rc_succ (count_one w) two
  have nt := roc_live w cr three
  have er := roc_next w two
  have rt' := roc_next w three
  obtain ⟨io,yo,zo,wo⟩ := particle_roots w (am_one_live w) (roc_live w (count_one w) two) nt
    (ro_strict w er) (ro_strict w (ro_trans w er rt')) (ro_strict w rt')
    (test o (.inl am_refl)) (test e (.inr (.inl am_refl)))
    (test r (.inr (.inr (.inl am_refl)))) (test t (.inr (.inr (.inr am_refl))))
  exact ⟨io,((am_zero w tJ).mp yo).resolve_left nt,
    ((am_zero w tN).mp zo).resolve_left nt,wo⟩

theorem particle_blend_total (w : rw_marked Q e o f M D₀ P)
    (probe : Blend Q e o m B C D i j n p z) (I J N W : X) :
    ∃ y, Blend Q e o m B C D I J N W y := by
  obtain ⟨_,_,_,_,_,_,mi,bj,cn,dp,_⟩ := probe
  obtain ⟨a,mI,_⟩ := am_total w (ad_axis w mi) I
  obtain ⟨b,bJ,_⟩ := am_total w (ad_axis w bj) J
  obtain ⟨c,cN,_⟩ := am_total w (ad_axis w cn) N
  obtain ⟨d,dW,_⟩ := am_total w (ad_axis w dp) W
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨h,ac⟩ := add a c
  obtain ⟨l,bd⟩ := add b d
  obtain ⟨y,hl⟩ := add h l
  exact ⟨y,a,b,c,d,h,l,mI,bJ,cN,dW,ac,bd,hl⟩

/-- A single common result on each order shell determines
    all four input rows of the combination. -/
theorem particle_distinguish (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (same : ∀ a, SectionOrder Q e o K a → ∃ x q s m B C D z,
      DegreeRow Q e o K x a q s m B C D ∧ Blend Q e o m B C D I J N W z ∧ Blend Q e o m B C D A E F G z) :
    SameRow Q I A ∧ SameRow Q J E ∧ SameRow Q N F ∧ SameRow Q W G := by
  have sub := (an_group w).reversible.onto
  obtain ⟨i,ai⟩ := sub I A
  obtain ⟨j,bj⟩ := sub J E
  obtain ⟨n,cn⟩ := sub N F
  obtain ⟨p,dp⟩ := sub W G
  have zero : ∀ a, SectionOrder Q e o K a → ∃ x q s m B C D,
      DegreeRow Q e o K x a q s m B C D ∧ Blend Q e o m B C D i j n p o := by
    intro a order
    obtain ⟨x,q,s,m,B,C,D,z,row,left,right⟩ := same a order
    obtain ⟨y,delta⟩ := particle_blend_total w left i j n p
    obtain ⟨_,zy⟩ := (an_group w).reversible.toProbeSum.total z y
    have eq := particle_blend_same w (particle_blend_add w left delta ai bj cn dp zy) right
    have yo := (an_group w).cancel zy ((rc_add_zero w am_refl).mpr am_refl) eq
    obtain ⟨_,_,_,_,_,_,ma,be,cf,dg,ac,bd,sum⟩ := delta
    exact ⟨x,q,s,m,B,C,D,row,_,_,_,_,_,_,ma,be,cf,dg,ac,bd,
      (ag_rows w am_refl am_refl yo).mp sum⟩
  obtain ⟨io,jo,no,po⟩ := particle_independent w kc lp two three zero
  exact ⟨(rc_add_zero w io).mp ai,(rc_add_zero w jo).mp bj,
    (rc_add_zero w no).mp cn,(rc_add_zero w po).mp dp⟩

#print axioms particle_independent
#print axioms particle_blend_total
#print axioms particle_distinguish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
