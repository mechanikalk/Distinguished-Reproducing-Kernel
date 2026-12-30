import ParticleAreaBalance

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

/-- The square plus the two composition orders acts by the count
    of readings in the cycle. The coefficient c is still free here. -/
theorem particle_area_sum (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o)
    (pi : PowerSpace Q e o K r I') (ri : Aligned Q e i) (rk : Aligned Q e k)
    (other : PlaneFit Q e o I' (BlockTwo Q e o f) i e k o)
    (ik : IntrinsicSum Q i k h) (ch : IntrinsicSum Q c h o)
    (xu : AreaOutput Q e o f H' x u) (xv : AreaOutput Q e o f I' x v)
    (us : AreaOutput Q e o f H' u s) (up : AreaOutput Q e o f I' u p)
    (vq : AreaOutput Q e o f H' v q)
    (pq : IntrinsicSum Q p q y) (ys : IntrinsicSum Q y s z) :
    am_mul Q e o t x z := by
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨I,cc⟩ := sum c c
  obtain ⟨J,ii⟩ := sum i i
  obtain ⟨W,kk⟩ := sum k k
  obtain ⟨l,hh⟩ := sum h h
  have jw := raq_medial w ik ik ii kk hh
  have il := raq_neg_add w ch ch cc hh
  have rI := an_sum_axis w rc rc cc
  have rJ := an_sum_axis w ri ri ii
  have rW := an_sum_axis w rk rk kk
  obtain ⟨a,b,_,_,_,xa,xb,_⟩ := particle_tripod_point w x
  obtain ⟨A,ia,_⟩ := am_total w rI a
  obtain ⟨B,ib,_⟩ := am_total w rI b
  obtain ⟨C,ja,_⟩ := am_total w rJ a
  obtain ⟨D,wb,_⟩ := am_total w rW b
  obtain ⟨_,ab⟩ := sum a B
  obtain ⟨_,ba⟩ := sum b A
  obtain ⟨_,ad⟩ := sum a D
  obtain ⟨_,bc⟩ := sum b C
  obtain ⟨_,ia',_⟩ := am_total w rI A
  obtain ⟨_,ib',_⟩ := am_total w rI B
  obtain ⟨_,wa',_⟩ := am_total w rW A
  obtain ⟨_,jb',_⟩ := am_total w rJ B
  obtain ⟨_,ic',_⟩ := am_total w rI C
  obtain ⟨_,id',_⟩ := am_total w rI D
  obtain ⟨U,V,se,sf,s₁,s₂⟩ := particle_area_order w kc two three
    ph rc rc fit cc cc ph rc rc fit cc cc xa xb ia ib ia ib ab ba ia' ib' xu us
  obtain ⟨E,F,pe,pf,p₁,p₂⟩ := particle_area_order w kc two three
    ph rc rc fit cc cc pi ri rk other ii kk xa xb ia ib ja wb ab ba wa' jb' xu up
  obtain ⟨G,H,qe,qf,q₁,q₂⟩ := particle_area_order w kc two three
    pi ri rk other ii kk ph rc rc fit cc cc xa xb ja wb ia ib ad bc ic' id' xv vq
  obtain ⟨m,eg⟩ := sum E G
  obtain ⟨n,fh⟩ := sum F H
  obtain ⟨_,mu⟩ := sum m U
  obtain ⟨_,nv⟩ := sum n V
  have ta := particle_area_balance w two three jw il ia ja ab ad ia' wa' ic' s₁ p₁ q₁ eg mu
  have tb := particle_area_balance w two three (an_swap w jw) il ib wb ba bc ib' jb' id' s₂ p₂ q₂ fh nv
  obtain ⟨_,tx,_⟩ := am_total w (ad_axis w ta) x
  exact am_move w tx am_refl am_refl (frame_separates w (particle_primitive_basis w)
    (ap_linear w xa tx ta) (ap_add w (ap_add w pe qe pq eg) se ys mu)
    (ap_linear w xb tx tb) (ap_add w (ap_add w pf qf pq fh) sf ys nv))

#print axioms particle_area_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
