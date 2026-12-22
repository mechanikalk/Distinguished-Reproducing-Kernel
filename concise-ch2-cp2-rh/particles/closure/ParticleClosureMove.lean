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

/-- The unit product of the two frame gains fixes the entire area. -/
theorem particle_closure_area (w : rw_marked Q e o f M D₀ P)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (ab : am_mul Q e o a b e)
    (xu : R' x u) (yv : R' y v) (xy : wa Q e f o x y d) : wa Q e f o u v d := by
  obtain ⟨i,j,k,l,p,q,xi,xj,yk,yl,il,jk,dq⟩ := xy
  obtain ⟨A,ue,_⟩ := ap_total w u e
  obtain ⟨B,uf,_⟩ := ap_total w u f
  obtain ⟨C,ve,_⟩ := ap_total w v e
  obtain ⟨D,vf,_⟩ := ap_total w v f
  have ai := fr x u i A xu ((first x i).mpr xi) ((first u A).mpr ue)
  have bj := gr x u j B xu ((second x j).mpr xj) ((second u B).mpr uf)
  have ak := fr y v k C yv ((first y k).mpr yk) ((first v C).mpr ve)
  have bl := gr y v l D yv ((second y l).mpr yl) ((second v D).mpr vf)
  exact ⟨A,B,C,D,p,q,ue,uf,ve,vf,aq_quad w ab il ai bl am_one_left,
    aq_quad w (aq_comm w ab (ad_axis w bj)) jk bj ak am_one_left,dq⟩

/-- Moving the two inputs of the area equation moves the output
    by exactly the same motion. -/
theorem particle_closure_move (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R') (dk : TableAction K S')
    (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v d, R' x u → R' y v → wa Q e f o x y d → wa Q e f o u v d)
    (move : SectionMove R' I' H')
    (xu : R' x u) (yv : R' y v)
    (xy : AreaOutput Q e o f I' x y) : AreaOutput Q e o f H' u v := by
  intro t
  obtain ⟨s,ts⟩ := dk.total t
  have st := (inv s t).mpr ts
  obtain ⟨z,i,j,k,d,p,xs,xi,sj,zk,ys,id,pj⟩ := xy s
  obtain ⟨q,zq⟩ := ck.total z
  exact ⟨q,i,j,k,d,p,(hs_action_linear w kc lp ck).2.2.1 xu st zq xs,
    (move xu i).mp xi,(move st j).mp sj,(move zq k).mp zk,area y s v t d yv st ys,id,pj⟩

#print axioms particle_closure_area
#print axioms particle_closure_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
