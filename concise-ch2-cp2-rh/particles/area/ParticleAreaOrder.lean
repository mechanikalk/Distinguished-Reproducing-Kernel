import ParticleAreaTotal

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

/-- Keep both output coordinates of the composite, with all the
    diagonal products on the left. This avoids divisions, even if
    either quadratic is singular. -/
theorem particle_area_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (ri : Aligned Q e i) (rk : Aligned Q e k)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i e k o)
    (ii : IntrinsicSum Q i i I) (kk : IntrinsicSum Q k k N)
    (pi : PowerSpace Q e o K r I') (rj : Aligned Q e j) (rl : Aligned Q e l)
    (other : PlaneFit Q e o I' (BlockTwo Q e o f) j e l o)
    (jj : IntrinsicSum Q j j J) (ll : IntrinsicSum Q l l W)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b)
    (ia : am_mul Q e o I a A) (nb : am_mul Q e o N b B)
    (ja : am_mul Q e o J a C) (wb : am_mul Q e o W b D)
    (ab : IntrinsicSum Q a B u) (ba : IntrinsicSum Q b A v)
    (wa' : am_mul Q e o W A E) (jb : am_mul Q e o J B F)
    (xy : AreaOutput Q e o f H' x y) (yz : AreaOutput Q e o f I' y z) :
    ∃ c d, ap_value Q e o z e c ∧ ap_value Q e o z f d ∧
      (∃ s, IntrinsicSum Q c E s ∧ IntrinsicSum Q s D u) ∧
      (∃ t, IntrinsicSum Q d F t ∧ IntrinsicSum Q t C v) := by
  have law := an_group w
  obtain ⟨_,q,_,_,h,ye,yq,ia',nb',ab',ba',qh⟩ :=
    particle_area_coords w kc two three ph ri rk fit ii kk xa xb xy
  have au := law.single ((ag_rows w am_refl (am_congr w nb' nb am_refl am_refl) am_refl).mp ab') ab
  have hv := law.single ((ag_rows w am_refl (am_congr w ia' ia am_refl am_refl) am_refl).mp ba') ba
  have qv := (ag_rows w am_refl hv am_refl).mp qh
  obtain ⟨c,d,U,_,p,zc,zd,ju,wq,uc,qp,dp⟩ :=
    particle_area_coords w kc two three pi rj rl other jj ll (ap_compat w ye am_refl am_refl au) yq yz
  obtain ⟨_,wv,_⟩ := am_total w (ad_axis w wb) v
  have inv := ag_distrib w qv wq wv (am_zero_right w (ad_axis w wb))
  have back := ro_back w uc inv
  have de := an_swap w (ag_distrib w ba wb wa' wv)
  obtain ⟨s,ce⟩ := law.reversible.toProbeSum.total c E
  obtain ⟨t,df⟩ := law.reversible.toProbeSum.total d F
  obtain ⟨h',du⟩ := law.reversible.toProbeSum.total d U
  have flipped := defect_assoc w du (an_swap w qp) dp
  have eq := an_unique w (an_swap w flipped) qv
  have du' := (ag_rows w am_refl am_refl eq).mp du
  exact ⟨c,d,zc,zd,⟨s,ce,defect_assoc w ce de back⟩,
    ⟨t,df,defect_assoc w df (an_swap w (ag_distrib w ab ja jb ju)) du'⟩⟩

#print axioms particle_area_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
