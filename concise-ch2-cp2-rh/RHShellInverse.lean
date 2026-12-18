import RHShellCube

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

/-- Reciprocal normalization uses the inverse of each positive vertex
    root. A genuine inverse is needed for the mixed amplitude. -/
theorem inverse_root_entry (w : rw_marked Q e o f M D P)
    (lift : ∀ i j a b, K i j a → am_mul Q e o a b e → L i j b)
    (hp : DiagonalRoot Q e o K x p) :
    ∃ r, DiagonalRoot Q e o L x r ∧ am_mul Q e o p r e := by
  obtain ⟨a,ha,pp,sq⟩ := hp
  obtain ⟨r,rr,_,_,pr,_⟩ := am_inverse w (ad_axis w sq) pp.2
  obtain ⟨i,ii,_⟩ := am_total w rr r
  exact ⟨r,⟨i,lift _ _ _ _ ha (aq_quad w pr pr sq ii am_one_left),inverse_positive w pp pr,ii⟩,pr⟩

theorem inverse_amplitude (w : rw_marked Q e o f M D P)
    (lift : ∀ i j a b, K i j a → am_mul Q e o a b e → L i j b)
    (h : Amplitude Q e o K x y u) (ut : NormAt Q e o u t) (nt : ¬ SameRow Q t o) :
    ∃ v n, Amplitude Q e o L x y v ∧ am_mul Q e o u v e ∧ NormAt Q e o v n ∧ am_mul Q e o t n e := by
  obtain ⟨p,q,c,a,hp,hq,pq,ha,uc⟩ := h
  obtain ⟨r,hr,pr⟩ := inverse_root_entry w lift hp
  obtain ⟨s,hs,qs⟩ := inverse_root_entry w lift hq
  obtain ⟨d,rs,_⟩ := am_total w (diagonal_live w hr).1 s
  have cd := aq_quad w pr qs pq rs am_one_left
  obtain ⟨v,rv,_,_,uv,_⟩ := am_inverse w (ad_axis w uc) (fun z => nt ((norm_zero w ut).mpr z))
  obtain ⟨b,vd,_⟩ := am_total w rv d
  obtain ⟨n,vn⟩ := scalar_norm w rv
  exact ⟨v,n,⟨r,s,d,b,hr,hs,rs,lift _ _ _ _ ha (aq_quad w uv cd uc vd am_one_left),vd⟩,
    uv,vn,norm_mul w ut vn uv ⟨e,am_star_one,am_one_left⟩⟩

#print axioms inverse_root_entry
#print axioms inverse_amplitude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
