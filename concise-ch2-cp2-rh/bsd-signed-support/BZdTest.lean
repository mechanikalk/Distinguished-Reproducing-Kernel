import BZdLength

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

/-- Test only crossings whose multiplier exceeds the prescribed power
    and which require more than k new primes at a simultaneous endpoint. -/
def BZdQuiet (Q : X → X → Prop) (e o k r : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
    ∀ n, Within Q e o b n → BZcMoment Q e o m r n G →
      ¬ ∃ c x j d t u y l v i, BLWeight Q e o G n c ∧
        BZdCross Q e o n m c x j d t u y l (BSpRough Q e o r G) ∧
        BSpAvoid Q e o r t ∧ rpow_at Q e o n k v ∧ Smaller Q e o v t ∧
        CountLength Q e o t i ∧ Smaller Q e o k i

theorem bzd_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (large : BZdLarge Q e o k r G) :
    BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZdQuiet Q e o k r G := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have out := bsp_rough_data w data hr nr
  have unit : BSpRough Q e o r G e e :=
    .inr ⟨fun p hp pe => (bsp_avoid_unit w e p hp pe pe).elim,one⟩
  have first := bcr_down w out (bkr_small w hA hB mask nh path hr nr)
  have transfer := (bfs_thin w src path).trans
    ((bfs_thin w data (bo_begin am_refl)).symm.trans
      ((bsl_layer w hA hB mask path hr nr).symm.trans (bfs_thin w out (bo_begin am_refl))))
  refine transfer.trans ⟨?_,?_⟩
  · intro thin m hm nm
    obtain ⟨b,hb,all⟩ := (be_after w).mp thin m hm nm
    refine ⟨b,hb,?_⟩
    rintro n late ⟨hn,nn,ne,_⟩ ⟨c,x,j,d,t,u,y,l,_,_,_,cross,_⟩
    have full := cross.1
    have weight := cross.2.2.2.2.2.1.1.1
    exact (bzd_cross w out unit hm hn nn ne weight full).mpr ⟨j,d,t,u,y,l,cross⟩
      (all n x hn nn late full)
  intro quiet
  apply (bcv_class w out first).mpr
  intro m hm nm
  obtain ⟨b,hb,test⟩ := quiet m hm nm
  obtain ⟨a,ha,high⟩ := large m hm
  obtain ⟨p,q,hp,np,hq,ok⟩ := bzc_moment w hA hB mask path nh hr nr hm nm
  obtain ⟨z,hz,after⟩ := bb_middle_after w hb ha
  obtain ⟨s,hs,later⟩ := bb_middle_after w hz hq
  refine ⟨e,p,count_one w,hp,np,s,hs,?_⟩
  intro n x y l hn nn sn con full mx sq
  have hx := bo_signed w (bo_sum_data w out) full
  refine (bhw_box w (whole_mul w (.inl hm) hx mx) (count_mul w hn hn sq)).resolve_right ?_
  intro bad
  obtain ⟨zn,qn,ne⟩ := later n sn
  obtain ⟨bn,an',_⟩ := after n zn
  have moment := ok n hn nn qn con
  apply test n bn moment
  obtain ⟨_,_,_,clean,c,_,_,_,_,_,nc,_⟩ := moment
  have weight := (bzc_shared w data hn hr nr hn nn clean (fun _ _ hit => hit) nc).2
  obtain ⟨j,d,t,u,Y,L,cross⟩ := (bzd_cross w out unit hm hn nn ne weight full).mp
    (fun bound => bad (be_read w bound mx sq am_one_left))
  obtain ⟨skip,v,power,low⟩ := high n c x j d t u Y L hn nn an' cross
  obtain ⟨g,len,kg⟩ := bzd_length w hn nn hk cross.2.2.2.2.1 power low
  exact ⟨c,x,j,d,t,u,Y,L,v,g,nc,cross,skip,power,low,len,kg⟩

#print axioms BZdQuiet
#print axioms bzd_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
