import ParticleMeanReturn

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Fit the coefficients using the two measured endpoints and mean. -/
theorem particle_shared_fit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ph : PowerSpace Q e o K r H') (ei : H' e i) (fk : H' f k)
    (hj : CyclicMean Q e o t x y z H' j) :
    PlaneFit Q e o H' (BlockTwo Q e o f) i j k o := by
  obtain ⟨a,b,c,ra,rb,rc,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  obtain ⟨ea,fc⟩ := particle_tripod_ends w kc ph fit
  have ai := particle_section_single w kc two three ph.1 ea ei
  have ck := particle_section_single w kc two three ph.1 fc fk
  have jb := (mixed H' a b c ph ra rb rc fit j).mp hj
  intro u A B C D block
  obtain ⟨v,uv,blend⟩ := fit u A B C D block
  exact ⟨v,uv,particle_blend_move w blend ⟨ai,am_rev jb,ck,am_refl⟩⟩

/-- The mixed coefficient stays fixed under exchange. Both endpoints
    exchange places on the full graph, including zero readings. -/
theorem particle_shared_flip (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (swap : ∀ x y, W' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (ph : PowerSpace Q e o K r H') (pc : PowerSpace Q e o K r C')
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (other : PlaneFit Q e o C' (BlockTwo Q e o f) k j i o) :
    SectionMove W' H' C' := by
  intro u v uv z
  obtain ⟨a,b,l,m,n,ua,ub,aa,ab,bb,block⟩ := particle_tripod_point w u
  have vb := (first v b).mp ((swap u v uv b).2.mp ((second u b).mpr ub))
  have va := (second v a).mp ((swap u v uv a).1.mp ((first u a).mpr ua))
  have flipped := particle_tripod_block w vb va bb (aq_comm w ab ub.1) aa
  obtain ⟨p,up,A,B,C,D,R,S,li,mj,nk,zero,ac,bd,rs⟩ := fit u l m n o block
  obtain ⟨q,vq,blend⟩ := other v n m l o flipped
  have pq := particle_blend_same w
    ⟨C,B,A,D,R,S,nk,mj,li,zero,an_swap w ac,bd,rs⟩ blend
  exact ⟨fun uz => particle_section_rows w kc pc.1 vq
      (am_trans (am_rev pq) (particle_section_single w kc two three ph.1 up uz)),
    fun vz => particle_section_rows w kc ph.1 up
      (am_trans pq (particle_section_single w kc two three pc.1 vq vz))⟩

#print axioms particle_shared_fit
#print axioms particle_shared_flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
