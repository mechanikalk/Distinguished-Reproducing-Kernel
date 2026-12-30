import BYmBase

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Only the initial coefficient is used at primes above r. Every input
    to the depth-i row is now explicitly confined to primes through r. -/
def BYmRead (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (n r v : X) : Prop :=
  BYmBase Q e o F (BFsKeep Q o
    (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) G) n r v

theorem bym_move (w : rw_marked Q e o f M D P) (out : BOData Q e o H)
    (hn : rc_count Q e o n) (cut : BYlCut Q e o n r)
    (move : ∀ d x, (∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r) →
      G d x → H d x) (read : BYmBase Q e o F G n r v) :
    BYmBase Q e o F H n r v := by
  obtain ⟨hr,_,z,_,_,_,rr,nz,_⟩ := byl_cut w hn cut
  obtain ⟨t,_,_,cover,only⟩ := bqr_cover w hr
  obtain ⟨s,b,inner,outer,sb⟩ := read
  refine ⟨s,b,?_,?_,sb⟩
  · refine bqr_scan w ?_ inner
    intro d y _ _ _ dy
    refine bqr_scan w ?_ dy
    rintro m x _ _ _ (⟨yes,hit⟩|miss)
    · exact .inl ⟨yes,move m x yes hit⟩
    exact .inr miss
  refine bqr_scan w ?_ outer
  rintro p x hp np _ ⟨a,u,(⟨⟨prime,large⟩,pa⟩|⟨miss,ao⟩),obs,au⟩
  · refine ⟨a,u,.inl ⟨⟨prime,large⟩,pa⟩,?_,au⟩
    refine bqr_scan w ?_ obs
    intro d y _ _ dn dy
    refine bqr_scan w ?_ dy
    rintro m h hm nm md (⟨j,hj,pj,hit⟩|skip)
    · have mr := bqr_small w hr rr hm (within_trans w md (within_trans w dn nz)) hp large hj pj
      have jt := cover j hj (fun jo => nm ((am_zero w pj).mpr (.inr jo))) mr
      exact .inl ⟨j,hj,pj,move j h (fun q hq qj => only q hq (cd_trans w qj jt)) hit⟩
    exact .inr skip
  obtain ⟨l,hl⟩ := (bk_at_data w out hn).1 p hp np
  obtain ⟨y,al,_⟩ := am_total w (ad_axis w au) l
  have yx := am_trans ((am_zero w al).mpr (.inl ao)) (am_rev ((am_zero w au).mpr (.inl ao)))
  exact ⟨a,l,.inr ⟨miss,ao⟩,hl,am_move w al am_refl am_refl yx⟩

theorem bym_read (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (cut : BYlCut Q e o n r) :
    BYmBase Q e o F G n r v ↔ BYmRead Q e o F G n r v := by
  have hr := (byl_cut w hn cut).1
  exact ⟨bym_move w (bfs_keep w data (bsm_test w hr)) hn cut (fun _ _ hit val => .inl ⟨hit,val⟩),
    bym_move w data hn cut (fun _ _ hit val => (val.resolve_right (fun bad => bad.1 hit)).2)⟩

#print axioms BYmRead
#print axioms bym_move
#print axioms bym_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
