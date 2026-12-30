import BClReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- After a hit at a, each subsequent first sum covers its lower
    bound l. When the endpoint is at least twice a, two copies of
    that part of the double total cover m copies of l. -/
theorem bpy_weight (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → G i a → rc_count Q e o a)
    (hl : rc_count Q e o l) (hm : rc_count Q e o m)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (aa' : IntrinsicSum Q a a b) (am' : Within Q e o b m)
    (ax : G a x) (lx : Within Q e o l x)
    (full : BOTotal Q e o G m v) (ml : am_mul Q e o m l u) :
    ∃ t, IntrinsicSum Q v v t ∧ Within Q e o u t := by
  have grp := an_group w
  obtain ⟨d,hd,bd⟩ := am'
  obtain ⟨h,ad⟩ := grp.reversible.toProbeSum.total a d
  have hh := count_add w ha hd ad
  have ah := az_rotate w aa' ad bd
  have sums := bo_sum_data w data
  obtain ⟨z,prev⟩ := bo_exists w sums (rc_null am_refl) ha
  obtain ⟨y,last⟩ := bo_exists w data (rc_null am_refl) hm
  have hy := (biv_seen w last (fun _ _ hi ni _ => pos _ _ hi ni)).1
  have hz := (biv_seen w prev (fun _ _ _ _ _ read =>
    (biv_seen w read (fun _ _ hi ni _ => pos _ _ hi ni)).1)).1
  obtain ⟨p,_,hp⟩ := cd_mul w hh hl
  obtain ⟨q,_,hq⟩ := cd_mul w hh hy
  obtain ⟨_,_,zs,ps,_⟩ := bcn_range w sums ha hh ah prev full hl hy hp hq
    (fun _ _ hi _ ai im read =>
      ⟨within_trans w lx (bnp_sum_hit w data pos hi read ha na ai ax),
        (bsz_flat_mono w data pos hi hm im read last).2⟩)
  have pv := within_trans w ps ⟨z,hz,an_swap w zs⟩
  obtain ⟨r,_,al⟩ := cd_mul w ha hl
  have rp := be_mono w hl ⟨d,hd,ad⟩ (aq_comm w al (cd_axis w hl))
    (aq_comm w hp (cd_axis w hl))
  obtain ⟨t,vv⟩ := grp.reversible.toProbeSum.total v v
  exact ⟨t,vv,bds_harmonic_add w (within_trans w rp pv) pv (ad_right w grp ah al hp ml) vv⟩

#print axioms bpy_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
