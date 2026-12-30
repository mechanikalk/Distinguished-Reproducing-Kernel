import ParticleAreaOutput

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

/-- The extra terms between the two inputs are exactly the
    cross terms of the three existing quadratic readings. -/
theorem particle_area_expand (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H') (ri : Aligned Q e i) (rj : Aligned Q e j)
    (rk : Aligned Q e k) (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b)
    (yu : ap_value Q e o y e u) (yv : ap_value Q e o y f v)
    (au : am_mul Q e o a u A) (av : am_mul Q e o a v B)
    (ub : am_mul Q e o u b C) (bv : am_mul Q e o b v D)
    (left : IntrinsicSum Q A A U) (middle : IntrinsicSum Q B C V)
    (right : IntrinsicSum Q D D W) (cross : Blend Q e o i j k o U V W o d) :
    ∃ z l m n p, IntrinsicSum Q x y z ∧ H' x l ∧ H' y m ∧ H' z n ∧
      IntrinsicSum Q l d p ∧ IntrinsicSum Q p m n := by
  have sum := (an_group w).reversible.toProbeSum.total
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  obtain ⟨z,xy⟩ := sum x y
  obtain ⟨h,ae⟩ := sum a u
  obtain ⟨q,bf⟩ := sum b v
  have ze := ap_add w xa yu xy ae
  have zf := ap_add w xb yv xy bf
  obtain ⟨I,aa,_⟩ := am_total w xa.1 a
  obtain ⟨J,ab,_⟩ := am_total w xa.1 b
  obtain ⟨N,bb,_⟩ := am_total w xb.1 b
  obtain ⟨_,uu,_⟩ := am_total w yu.1 u
  obtain ⟨_,uv,_⟩ := am_total w yu.1 v
  obtain ⟨_,vv,_⟩ := am_total w yv.1 v
  obtain ⟨E,ee,_⟩ := am_total w ze.1 h
  obtain ⟨F,ef,_⟩ := am_total w ze.1 q
  obtain ⟨G,ff,_⟩ := am_total w zf.1 q
  obtain ⟨l,xl,lx⟩ := fit _ _ _ _ _ (particle_tripod_block w xa xb aa ab bb)
  obtain ⟨m,ym,my⟩ := fit _ _ _ _ _ (particle_tripod_block w yu yv uu uv vv)
  obtain ⟨p,ld⟩ := sum l d
  obtain ⟨n,pm⟩ := sum p m
  obtain ⟨_,al⟩ := sum I U
  obtain ⟨_,bm⟩ := sum J V
  obtain ⟨_,cr⟩ := sum N W
  have le := az_expand w ae ae ee aa au (aq_comm w au yu.1) uu left al
  have mi := az_expand w ae bf ef ab av ub uv middle bm
  have rt := az_expand w bf bf ff bb bv (aq_comm w bv yv.1) vv right cr
  have part := particle_blend_add w (particle_blend_swap w ri rj rk (am_null w) lx) cross al bm cr oo ld
  have all := particle_blend_add w part (particle_blend_swap w ri rj rk (am_null w) my) le mi rt oo pm
  exact ⟨z,l,m,n,p,xy,xl,ym,particle_coupling_read w kc ph.1 fit
    (particle_tripod_block w ze zf ee ef ff)
    (particle_blend_swap w (am_closed w ee ze.1) (am_closed w ef zf.1) (am_closed w ff zf.1) (am_null w) all),
    ld,pm⟩

#print axioms particle_area_expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
