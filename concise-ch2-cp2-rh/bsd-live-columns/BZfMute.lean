import BZfSignal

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- Does this multiplicity disappear on all sufficiently late crossings
    outside one fixed set of exceptional prime divisors? -/
def BZfMute (Q : X → X → Prop) (e o A B i r : X) (F G : X → X → Prop) (a : X) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b g, rc_count Q e o b ∧ rc_count Q e o g ∧ ¬ SameRow Q g o ∧
      ∀ n, Within Q e o b n → Within Q e o r n → BZcMoment Q e o m r n G →
        ¬ ∃ c x j d t u y l p, BLWeight Q e o G n c ∧
          BZdCross Q e o n m c x j d t u y l G ∧ CountPrime Q e o p ∧
          CountDvd Q e o p t ∧ ¬ CountDvd Q e o p g ∧ BZfSignal Q e o A B p i n u F G a

theorem bzf_fresh (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nt : ¬ SameRow Q t o)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (gn : Within Q e o g n)
    (many : BZeMany Q e o n o t) :
    ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p g := by
  obtain ⟨v,_,power,_,_,_,all⟩ := many
  obtain ⟨a,b,_,ha,_,ab,_,which,va,_⟩ := all g hg ng gn
  have ve := (rpow_zero_iff w (cd_axis w hn) am_refl).mp power
  have ne : ¬ SameRow Q a e := fun ae =>
    read_no_back w va ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ae (am_rev ve))⟩
  obtain ⟨p,hp,pa⟩ := count_prime_factor w ha
    (fun ao => nt ((am_zero w ab).mpr (.inl ao))) ne
  exact ⟨p,hp,(which p hp).mp pa⟩

theorem bzf_mute (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (scale : BZfScale Q e o A B i F s) (a : X) :
    BZfMute Q e o A B i r F G a ↔ BOFades Q e o (BUCoeff Q e o A B h) i ∨ ¬ SameRow Q a s := by
  have large := bze_large w hA hB mask nh path (rc_null (a:=o) am_refl)
  have test := bze_test w hA hB mask nh path hr nr large
  obtain ⟨g,hg,ng,all⟩ := bzf_scale w hA hB mask path scale
  constructor
  · intro quiet
    rcases hs_row_cases w a s with eq | ne
    · refine .inl (test.mpr ?_)
      intro m hm nm
      obtain ⟨b,z,hb,hz,nz,no⟩ := quiet m hm nm
      obtain ⟨v,hv,nv,both⟩ := bv_join w (bv_keep hg ng) (bv_keep hz nz)
      obtain ⟨k,hk,after⟩ := bb_middle_after w hb hv
      refine ⟨k,hk,?_⟩
      rintro n kn rn mom ⟨c,x,j,d,t,u,y,l,wt,cross,many⟩
      obtain ⟨bn,vn,_⟩ := after n kn
      have nt := cross.2.2.2.2.1.2.1
      obtain ⟨p,hp,pt,miss⟩ := bzf_fresh w mom.1 nt hv nv vn many
      obtain ⟨pg,pz⟩ := both p hp miss
      have hit := (all p hp pg n m c x j d t u y l mom.1 mom.2.1 cross pt).2 a
      exact no n bn rn mom ⟨c,x,j,d,t,u,y,l,p,wt,cross,hp,pt,pz,hit.mpr eq⟩
    exact .inr ne
  rintro (fade | ne) m hm nm
  · obtain ⟨b,hb,no⟩ := test.mp fade m hm nm
    obtain ⟨z,hz,high⟩ := large m hm
    obtain ⟨k,hk,after⟩ := bb_middle_after w hb hz
    refine ⟨k,g,hk,hg,ng,?_⟩
    rintro n kn rn mom ⟨c,x,j,d,t,u,y,l,p,wt,cross,_⟩
    obtain ⟨bn,zn,_⟩ := after n kn
    exact no n bn rn mom ⟨c,x,j,d,t,u,y,l,wt,cross,
      high n c x j d t u y l mom.1 mom.2.1 zn cross⟩
  refine ⟨o,g,rc_null am_refl,hg,ng,?_⟩
  rintro n _ _ mom ⟨c,x,j,d,t,u,y,l,p,_,cross,hp,pt,pg,hit⟩
  exact ne (((all p hp pg n m c x j d t u y l mom.1 mom.2.1 cross pt).2 a).mp hit)

#print axioms BZfMute
#print axioms bzf_fresh
#print axioms bzf_mute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
