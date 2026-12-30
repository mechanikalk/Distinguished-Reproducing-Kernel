import BZcChange
import BZcUniform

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

/-- Both rows use the same endpoint restrictions on G. The inside
    bound is uniform in the support before either middle scan is read. -/
theorem bzc_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (data : BOData Q e o H) (first : BCrSmall Q e o H)
    (same : ∀ n t c, rc_count Q e o t → rc_count Q e o n → ¬ SameRow Q n o →
      ¬ SameRow Q n e → BSpAvoid Q e o r n → BFsInside Q e o t n →
      BLWeight Q e o G n c → BZcMiddle Q e o t n c H)
    (bound : ∀ m, rc_count Q e o m → ∃ b, rc_count Q e o b ∧ ∀ n t v x,
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      rc_count Q e o t → ¬ SameRow Q t o → rpow_at Q e o n k v → Within Q e o t v →
      BSpAvoid Q e o r t →
      BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) H) n x → BEBox Q e o m e n x) :
    BOThin Q e o H ↔ BZcTest Q e o k r G H := by
  have double : ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ IntrinsicSum Q m m j := by
    intro m hm nm
    obtain ⟨j,mm⟩ := (an_group w).reversible.toProbeSum.total m m
    have pos := roc_nonnegative w hm
    exact ⟨j,count_add w hm hm mm,fun jo => nm (ro_proper w pos pos
      ((ag_rows w am_refl am_refl jo).mp mm)).1,mm⟩
  constructor
  · intro thin m hm nm
    obtain ⟨j,hj,nj,mm⟩ := double m hm nm
    obtain ⟨b,hb,all⟩ := (be_after w).mp thin j hj nj
    obtain ⟨d,hd,part⟩ := bound j hj
    obtain ⟨l,hl,after⟩ := bb_middle_after w hb hd
    refine ⟨l,hl,?_⟩
    rintro n ln ⟨hn,nn,ne,clean,c,_,_,_,_,_,nc,_⟩
    obtain ⟨bn,dn,_⟩ := after n ln
    obtain ⟨v,nv,le⟩ := bzc_power w hn nn hk nk
    have split := bzb_split w data hn hn
    obtain ⟨x,u,z,full,inside,out⟩ := split.1
    have small := part n n v u hn nn dn hn nn nv le clean inside
    have rest := ((split.2 x u z full inside out).2 m j hm mm small).1 (all n x hn nn bn full)
    have id : BFsInside Q e o n n := fun _ _ hit => hit
    exact ⟨n,v,z,hn,nn,clean,id,nv,le,(same n n c hn hn nn ne clean id nc).2.2 z out,rest⟩
  intro test
  apply (bcv_class w data first).mpr
  intro m hm nm
  obtain ⟨j,hj,nj,mm⟩ := double m hm nm
  obtain ⟨b,hb,choose⟩ := test j hj nj
  obtain ⟨d,hd,part⟩ := bound j hj
  obtain ⟨l,hl,after⟩ := bb_middle_after w hb hd
  obtain ⟨p,q,hp,np,hq,ok⟩ := bzc_moment w hA hB mask path nh hr nr hj nj
  obtain ⟨L',hL,late⟩ := bb_middle_after w hl hq
  refine ⟨e,p,count_one w,hp,np,L',hL,?_⟩
  intro n x y a hn nn Ln con full mx sq
  obtain ⟨ln,qn,_⟩ := late n Ln
  obtain ⟨bn,dn,ne⟩ := after n ln
  have atN := ok n hn nn qn con
  obtain ⟨t,v,z,ht,nt,clean,id,nv,le,diff,small⟩ := choose n bn atN
  obtain ⟨_,_,_,avoid,c,_,_,_,_,_,nc,_⟩ := atN
  have split := bzb_split w data ht hn
  obtain ⟨_,u,z',_,inside,out⟩ := split.1
  have zz := bzc_identify w data ht hn (same n t c ht hn nn ne avoid id nc) out diff
  obtain ⟨g,b',d',jz,nn',eb,box⟩ := small
  have rest : BEBox Q e o j e n z' := ⟨g,b',d',am_move w jz am_refl zz am_refl,nn',eb,box⟩
  have low := part n t v u hn nn dn ht nt nv le clean inside
  exact be_read w (((split.2 x u z' full inside out).2 m j hm mm low).2 rest) mx sq am_one_left

#print axioms bzc_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
