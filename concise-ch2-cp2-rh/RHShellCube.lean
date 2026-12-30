import RHShell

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Cubing commutes with positive diagonal normalization.
    No nonzero mixed entry is required. -/
theorem cube_root_entry (w : rw_marked Q e o f M D P)
    (lift : ∀ i j a b, K i j a → hs_cube Q e o a b → L i j b)
    (hp : DiagonalRoot Q e o K x p) :
    ∃ r, DiagonalRoot Q e o L x r ∧ hs_cube Q e o p r := by
  obtain ⟨a,ha,pp,sq⟩ := hp
  obtain ⟨r,pr,rr⟩ := denominator_cube w (ad_axis w sq)
  obtain ⟨i,ii,_⟩ := am_total w rr r
  exact ⟨r,⟨i,lift _ _ _ _ ha (hs_cube_product w pr pr sq ii),cube_positive w pr pp,ii⟩,pr⟩

theorem cube_amplitude (w : rw_marked Q e o f M D P)
    (lift : ∀ i j a b, K i j a → hs_cube Q e o a b → L i j b)
    (h : Amplitude Q e o K x y u) (ut : NormAt Q e o u t) :
    ∃ v n, Amplitude Q e o L x y v ∧ hs_cube Q e o u v ∧ NormAt Q e o v n ∧ hs_cube Q e o t n := by
  obtain ⟨p,q,c,a,hp,hq,pq,ha,uc⟩ := h
  obtain ⟨r,hr,pr⟩ := cube_root_entry w lift hp
  obtain ⟨s,hs,qs⟩ := cube_root_entry w lift hq
  obtain ⟨d,rs,_⟩ := am_total w (diagonal_live w hr).1 s
  have cd := hs_cube_product w pr qs pq rs
  obtain ⟨v,uv,rv⟩ := denominator_cube w (ad_axis w uc)
  obtain ⟨b,vd,_⟩ := am_total w rv d
  obtain ⟨n,vn⟩ := scalar_norm w rv
  exact ⟨v,n,⟨r,s,d,b,hr,hs,rs,lift _ _ _ _ ha (hs_cube_product w uv cd uc vd),vd⟩,
    uv,vn,norm_cube w ut uv vn⟩

#print axioms cube_root_entry
#print axioms cube_amplitude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
