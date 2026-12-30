import ParticleCouplingReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A table motion carries the frame to a frame. Comparing its first
    column with the area companion of its second gives a unit scalar.
    The same scalar acts on the area of every pair, including dependent pairs. -/
theorem particle_alternating_area (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R') :
    ∃ d, PlaneDet Q e o f R' d ∧ NormAt Q e o d e ∧
      (∀ c, PlaneDet Q e o f R' c → SameRow Q c d) ∧
      ∀ x y p q a b, R' x p → R' y q → wa Q e f o x y a →
        am_mul Q e o d a b → wa Q e f o p q b := by
  obtain ⟨keep,single,add,mul⟩ := hs_action_linear w kc lp ck
  obtain ⟨u,eu⟩ := ck.total e
  obtain ⟨v,fv⟩ := ck.total f
  have frame := particle_primitive_basis w
  have vv := keep fv fv frame.2.2.1
  have target : PlaneFrame Q e o e v u :=
    ⟨frame.1,vv,keep eu eu frame.2.1,keep fv eu (ap_swap w frame.2.2.2 am_star_zero)⟩
  obtain ⟨j,base,jv,_⟩ := frame_complete w vv frame.1
  obtain ⟨d,unit,dj⟩ := frame_phase w base target
  have uv := wa_scale w jv dj (am_one_right w (ad_axis w dj))
  have det : PlaneDet Q e o f R' d := ⟨u,v,eu,fv,uv⟩
  refine ⟨d,det,unit,?_,?_⟩
  · rintro c ⟨p,q,ep,fq,pq⟩
    exact wa_unique w (wa_compat w pq (single ep eu) (single fq fv) am_refl) uv
  intro x y p q a b xp yq xy da
  refine area_all w det ?_ xy xp yq da
  rintro i j m n s t ⟨h,k,ie,jf,hk⟩ es ft mn
  obtain ⟨l,hl⟩ := ck.total h
  obtain ⟨r,kr⟩ := ck.total k
  exact ⟨l,r,mul es hl ie,mul ft kr jf,add hl kr mn hk⟩

/-- For a motion fixing the unit, its phase on the perpendicular line
    is exactly the determinant measured on the whole frame. -/
theorem particle_alternating_phase (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R') (fix : R' e e) (phase : AxisPhase Q e o R' s) :
    PlaneDet Q e o f R' s := by
  obtain ⟨v,fv⟩ := ck.total f
  have sf := phase f v (ap_swap w (particle_primitive_basis w).2.2.2 am_star_zero) fv
  obtain ⟨_,_,unit⟩ := ((particle_line_axis w kc lp ck fix s).mp phase).1
  exact ⟨e,v,fix,fv,area_scale_right w (wa_unit w) sf (am_one_right w (ad_axis w unit))⟩

/-- Each nonzero second input admits a first input giving nonzero area. -/
theorem particle_alternating_live (w : rw_marked Q e o f M D₀ P)
    (nonzero : ¬ SameRow Q y o) :
    ∃ x d, wa Q e f o x y d ∧ ¬ SameRow Q d o := by
  obtain ⟨d,yy,_⟩ := ap_total w y y
  have live : ¬ SameRow Q d o := fun h => nonzero ((ah_anisotropic w yy).mp h)
  obtain ⟨x,_,xy,_⟩ := frame_complete w yy live
  exact ⟨x,d,xy,live⟩

#print axioms particle_alternating_area
#print axioms particle_alternating_phase
#print axioms particle_alternating_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
