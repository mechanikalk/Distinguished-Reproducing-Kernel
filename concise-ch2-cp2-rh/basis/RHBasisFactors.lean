import RHBasisAdjacentTriple
import RHSignedMinor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c a' b' c' d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

variable {α β γ δ ρ σ τ ε θ ν μ ξ η φ ψ χ : X}

/-- Witnesses for the integer factors of the recurrence on the
    scaled bands. Here g=2n, h=2n², p=α+γ and q=β−1. -/
def BasisBalance (Q : X → X → Prop) (e o n α β γ δ : X) :=
  ∃ g h p q, IntrinsicSum Q n n g ∧ am_mul Q e o n g h ∧ IntrinsicSum Q h h β ∧
    IntrinsicSum Q γ g α ∧ IntrinsicSum Q α γ p ∧
    IntrinsicSum Q p e q ∧ IntrinsicSum Q q e β ∧ IntrinsicSum Q q q δ ∧
    rc_count Q e o α ∧ rc_count Q e o γ

/-- α=(n+1)(2n−1), γ=(n−1)(2n+1). Their difference is 2n.
    The equalities work on the actual names chosen for the factors. -/
theorem basis_sides (w : rw_marked Q e o f M D P)
    (mn : IntrinsicSum Q m e n) (nr : IntrinsicSum Q n e r)
    (nl : IntrinsicSum Q n m l) (nv : IntrinsicSum Q n r v)
    (ng : IntrinsicSum Q n n g) (nh : am_mul Q e o n g h)
    (rl : am_mul Q e o r l α) (mv : am_mul Q e o m v γ) :
    IntrinsicSum Q h m α ∧ IntrinsicSum Q γ r h ∧ IntrinsicSum Q γ g α := by
  have rn := ad_axis w nh
  have lg := (rc_add_step w mn nl).mp ng
  have gv := (rc_add_step w nr ng).mp nv
  have mr := (rc_add_step w nr (an_swap w nl)).mpr lg
  obtain ⟨x,nx,_⟩ := am_total w rn l
  obtain ⟨y,ny,_⟩ := am_total w rn v
  have hm := defect_assoc w (ag_distrib w lg nx (am_one_right w rn) nh)
    nl (ad_right w (an_group w) nr nx am_one_left rl)
  have cr := az_difference w (an_swap w (ad_right w (an_group w) mn mv am_one_left ny))
    (an_swap w (ag_distrib w gv nh (am_one_right w rn) ny)) nv
  exact ⟨hm,cr,az_rotate w cr (an_swap w mr) hm⟩

/-- All four factors are recovered counts. The last satisfies
    δ+2=2β, so that δ=8n²−2 without any division. -/
theorem basis_factors (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m)
    (mn : IntrinsicSum Q m e n) (nr : IntrinsicSum Q n e r) :
    ∃ l v g h α β γ δ t z, IntrinsicSum Q n m l ∧ IntrinsicSum Q n r v ∧
      am_mul Q e o r l α ∧ am_mul Q e o m v γ ∧
      IntrinsicSum Q n n g ∧ am_mul Q e o n g h ∧ IntrinsicSum Q h h β ∧
      IntrinsicSum Q e e t ∧ IntrinsicSum Q β β z ∧ IntrinsicSum Q δ t z ∧
      rc_count Q e o α ∧ rc_count Q e o β ∧ rc_count Q e o γ ∧ rc_count Q e o δ ∧
      BasisBalance Q e o n α β γ δ := by
  have add := (an_group w).reversible.toProbeSum.total
  have hn := rc_succ hm mn
  have hr := rc_succ hn nr
  obtain ⟨l,nl⟩ := add n m
  obtain ⟨v,nv⟩ := add n r
  obtain ⟨g,ng⟩ := add n n
  obtain ⟨h,nh,_⟩ := am_total w (am_star_axis w (rc_self w hn)) g
  obtain ⟨α,rl,_⟩ := am_total w (am_star_axis w (rc_self w hr)) l
  obtain ⟨γ,mv,_⟩ := am_total w (am_star_axis w (rc_self w hm)) v
  obtain ⟨β,hh⟩ := add h h
  obtain ⟨p,ac⟩ := add α γ
  obtain ⟨q,pq⟩ := add p e
  obtain ⟨δ,qq⟩ := add q q
  obtain ⟨t,ee⟩ := add e e
  obtain ⟨z,bb⟩ := add β β
  obtain ⟨ma,cr,cg⟩ := basis_sides w mn nr nl nv ng nh rl mv
  obtain ⟨x,ch⟩ := add γ h
  have xp := defect_assoc w ch ma (an_swap w ac)
  have xb := defect_assoc w (an_swap w ch) cr hh
  have xq := (rc_add_step w mn xp).mpr pq
  have qb := (rc_add_step w nr xq).mp xb
  have ca := count_mul w hr (count_add w hn hm nl) rl
  have cc := count_mul w hm (count_add w hn hr nv) mv
  have cq := rc_succ (count_add w ca cc ac) pq
  exact ⟨l,v,g,h,α,β,γ,δ,t,z,nl,nv,rl,mv,ng,nh,hh,ee,bb,
    raq_medial w qb qb qq ee bb,ca,rc_succ cq qb,cc,count_add w cq cq qq,
    g,h,p,q,ng,nh,hh,cg,ac,pq,qb,qq,ca,cc⟩

#print axioms BasisBalance
#print axioms basis_sides
#print axioms basis_factors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
