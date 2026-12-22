import ParticleClosureMove
import ParticleClosureGap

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

/-- For the cyclically related maps U,V,W, the shift at Sx
    gives W x + R V x = h S x. The shift at R V x then gives
    U V x + h R V x = t R² x. The critical gap h converts
    the right sides into each other. -/
theorem particle_closure_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t)
    (ck : TableAction K R') (dk : TableAction K S')
    (inv : ∀ u v, R' u v ↔ S' v u)
    (back : ∀ u v z, R' u v → S' u z → IntrinsicSum Q v z u)
    (area : ∀ x y u v d, R' x u → R' y v → wa Q e f o x y d → wa Q e f o u v d)
    (rev : ∀ x y u v d, S' x u → S' y v → wa Q e f o x y d → wa Q e f o u v d)
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (ph : PowerSpace Q e o K r H')
    (shift : ∀ x y u v p q, S' x y → AreaOutput Q e o f H' x u →
      AreaOutput Q e o f H' y v → R' u p → am_mul Q e o h x q → IntrinsicSum Q v q p)
    (square : ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) :
    ∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
      AreaOutput Q e o f J' x u → am_mul Q e o h u p := by
  intro x y p u xy yp xu
  have inv' := fun i j => (inv j i).symm
  have jh : SectionMove S' J' H' := fun {_ _} vu d => (hj ((inv _ _).mpr vu) d).symm
  have ij : SectionMove S' I' J' := fun {_ _} vu d => (ji ((inv _ _).mpr vu) d).symm
  obtain ⟨d,xd⟩ := dk.total x
  obtain ⟨i,di⟩ := dk.total d
  obtain ⟨q,yq⟩ := dk.total y
  obtain ⟨j,qj⟩ := dk.total q
  obtain ⟨v,uv⟩ := dk.total u
  obtain ⟨Y,yY⟩ := ck.total y
  obtain ⟨A,xA⟩ := ck.total x
  obtain ⟨B,aB⟩ := ck.total A
  have neg₁ := particle_factor_three w (R':=S')
    (fun i j l ij' jl => back j i l ((inv j i).mpr ij') jl) ((inv y Y).mp yY) yq qj
  have neg₂ := particle_factor_three w (R':=R')
    (fun i j l ij' jl => an_swap w (back j l i jl ((inv i j).mp ij'))) ((inv d x).mpr xd) xA aB
  have rh := az_diff_axis w phases.1 (ad_axis w phases.2.2) gap
  obtain ⟨D,hd,_⟩ := am_total w rh d
  have add := shift d i v j u D di (particle_closure_move w kc lp dk ck inv' rev jh xd uv xu)
    (particle_closure_move w kc lp dk ck inv' rev jh di qj
      (particle_closure_move w kc lp dk ck inv' rev ij xd yq xy))
    ((inv v u).mpr uv) hd
  have uY := ro_back w (an_swap w add) (an_swap w neg₁)
  obtain ⟨s,Ys,_⟩ := particle_area_total w kc two three ph Y
  obtain ⟨Z,sZ⟩ := ck.total s
  have tb := (hs_action_linear w kc lp ck).2.2.2 aB sZ (square A Y s (particle_closure_move w kc lp ck dk inv area ih xA yY xy) Ys)
  have hD := particle_closure_gap w phases gap norm neg₂ hd tb
  obtain ⟨M₁,hY,_⟩ := am_total w rh Y
  obtain ⟨_,hu,_⟩ := am_total w rh u
  have pY := shift Y y s p Z M₁ ((inv y Y).mp yY) Ys yp sZ hY
  have eq := (an_group w).cancel (an_swap w (ag_distrib w uY hu hY hD)) (an_swap w pY) am_refl
  exact am_move w hu am_refl am_refl eq

#print axioms particle_closure_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
