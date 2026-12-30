import ParticleAreaReturn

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

/-- The two off-diagonal contributions cancel because the cycle
    exchanges the gains. The mixed coefficient is one. Hence
    R L(x) = L(S x) + (a-b)x on the whole plane. -/
theorem particle_closure_shift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (gap : IntrinsicSum Q b h a)
    (ph : PowerSpace Q e o K r H') (ri : Aligned Q e i) (rk : Aligned Q e k)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i e k o)
    (ii : IntrinsicSum Q i i I) (kk : IntrinsicSum Q k k N) :
    ∀ x y u v p q, S' x y → AreaOutput Q e o f H' x u →
      AreaOutput Q e o f H' y v → R' u p → am_mul Q e o h x q → IntrinsicSum Q v q p := by
  intro x y u v p q xy xu yv up hx
  obtain ⟨l,m,_,_,_,xl,xm,_⟩ := particle_tripod_point w x
  obtain ⟨L₁,L₂,_,_,_,yl,ym,_⟩ := particle_tripod_point w y
  have bl := fs x y l L₁ xy ((first x l).mpr xl) ((first y L₁).mpr yl)
  have am' := gs x y m L₂ xy ((second x m).mpr xm) ((second y L₂).mpr ym)
  obtain ⟨c,d,C,D,s,uc,ud,ic,nd,ld,mc,ds⟩ :=
    particle_area_coords w kc two three ph ri rk fit ii kk xl xm xu
  obtain ⟨j',k',C',D',t',vj,vk,ic',nd',ld',mc',kt⟩ :=
    particle_area_coords w kc two three ph ri rk fit ii kk yl ym yv
  obtain ⟨A,B,_,_,_,pa,pb,_⟩ := particle_tripod_point w p
  have ac := fr u p c A up ((first u c).mpr uc) ((first p A).mpr pa)
  have bd := gr u p d B up ((second u d).mpr ud) ((second p B).mpr pb)
  obtain ⟨_,al,_⟩ := am_total w (ad_axis w ac) l
  obtain ⟨_,bm,_⟩ := am_total w (ad_axis w bd) m
  obtain ⟨_,bs,_⟩ := am_total w (ad_axis w bd) s
  obtain ⟨_,hl,_⟩ := am_total w (ad_axis w hx) l
  obtain ⟨M₁,hm,_⟩ := am_total w (ad_axis w hx) m
  have law := an_group w
  have firstSum := defect_assoc w (an_swap w ld') (ad_right w law gap bl hl al)
    (an_swap w (ag_distrib w ld al (raq_cross w nd am' nd') ac))
  have bs' := ag_distrib w mc bm (raq_cross w ic bl ic') bs
  have st := defect_assoc w (an_swap w bs') (ad_right w law gap bm hm am') (an_swap w mc')
  obtain ⟨_,km⟩ := law.reversible.toProbeSum.total k' M₁
  have neg := defect_assoc w km (an_swap w st) kt
  have same := an_unique w (an_swap w neg)
    (an_swap w (ag_distrib w ds bd bs (am_zero_right w (ad_axis w bd))))
  have secondSum := (ag_rows w am_refl am_refl same).mp km
  obtain ⟨_,vq⟩ := law.reversible.toProbeSum.total v q
  have eq := frame_separates w (particle_primitive_basis w)
    (ap_add w vj (ap_linear w xl hx hl) vq firstSum) pa
    (ap_add w vk (ap_linear w xm hx hm) vq secondSum) pb
  exact (ag_rows w am_refl am_refl eq).mp vq

#print axioms particle_closure_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
