import ParticleSquareSample
import ParticleSquareSlope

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

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Write F(s x) as s b + s² c + s³ d on the recovered ray.
    Its square has even part s² C. Comparing opposite readings and
    cancelling u = s² gives C = u c² + (b + u d)² for every nonzero u. -/
theorem particle_square_ray (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (square : SectionProduct Q e o F' F' G')
    (law : RayLaw Q e o F' x o b c d) (out : RayLaw Q e o G' x o B C D)
    (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d) :
    SameRow Q c o ∧ SameRow Q d o := by
  obtain ⟨q,cc,_⟩ := am_total w rc c
  have test : ∀ u, Aligned Q e u → (¬ SameRow Q u o) → ∃ a v h y,
      am_mul Q e o u q a ∧ am_mul Q e o u d v ∧ IntrinsicSum Q b v h ∧
      am_mul Q e o h h y ∧ IntrinsicSum Q a y C := by
    intro u ru nu
    obtain ⟨s,_,ss⟩ := rr_root w ru
    obtain ⟨p,sp,_⟩ := (an_group w).inverse s
    obtain ⟨g,v,h,k,W,uc,ud,bv,sk,uC,even⟩ :=
      particle_square_sample w kc two three sf sg square law out sp ss
    obtain ⟨a,uq,_⟩ := am_total w ru q
    obtain ⟨y,hh,_⟩ := am_total w (an_sum_axis w rb (am_closed w ud rd) bv) h
    obtain ⟨l,uy,_⟩ := am_total w ru y
    obtain ⟨j,ua,_⟩ := am_total w ru a
    obtain ⟨m,uu,_⟩ := am_total w ru u
    have gg := aq_quad w uu cc uc uc (am_compose w uu uq ua)
    have kk := aq_quad w ss hh sk sk uy
    obtain ⟨z,ay⟩ := (an_group w).reversible.toProbeSum.total a y
    obtain ⟨n,uz,_⟩ := am_total w ru z
    have nW := (an_group w).single (ag_distrib w ay ua uy uz) (even j l gg kk)
    exact ⟨a,v,h,y,uq,ud,bv,hh,(ag_rows w am_refl am_refl ((am_cancel w nu uz uC).mpr nW)).mp ay⟩
  obtain ⟨qo,doo⟩ := particle_square_slope w rb (am_closed w cc rc) rd test
  exact ⟨((am_zero w cc).mp qo).elim (fun h => h) (fun h => h),doo⟩

#print axioms particle_square_ray
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
