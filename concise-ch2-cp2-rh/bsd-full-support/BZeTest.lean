import BZeLarge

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

/-- Only the original row is tested. At each simultaneous endpoint
    the same first multiplier must have many prime factors even after
    removing those dividing r. -/
def BZeQuiet (Q : X → X → Prop) (e o k r : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
    ∀ n, Within Q e o b n → Within Q e o r n → BZcMoment Q e o m r n G →
      ¬ ∃ c x j d t u y l, BLWeight Q e o G n c ∧
        BZdCross Q e o n m c x j d t u y l G ∧ BZeMany Q e o n k t

theorem bze_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (large : BZeLarge Q e o k G) :
    BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZeQuiet Q e o k r G := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  refine (bfs_thin w src path).trans ⟨?_,?_⟩
  · intro thin m hm nm
    obtain ⟨b,hb,all⟩ := (be_after w).mp thin m hm nm
    refine ⟨b,hb,?_⟩
    rintro n late _ ⟨hn,nn,ne,_⟩ ⟨c,x,j,d,t,u,y,l,weight,cross,_⟩
    exact (bzd_cross w data one hm hn nn ne weight cross.1).mpr ⟨j,d,t,u,y,l,cross⟩
      (all n x hn nn late cross.1)
  intro quiet
  apply (bcv_class w data (bzb_nonunit w hA hB mask path nh).2.2).mpr
  intro m hm nm
  obtain ⟨b,hb,test⟩ := quiet m hm nm
  obtain ⟨a,ha,high⟩ := large m hm
  obtain ⟨p,q,hp,np,hq,ok⟩ := bzc_moment w hA hB mask path nh hr nr hm nm
  obtain ⟨z,hz,after⟩ := bb_middle_after w hb ha
  obtain ⟨v,hv,ready⟩ := bb_middle_after w hr hq
  obtain ⟨s,hs,later⟩ := bb_middle_after w hz hv
  refine ⟨e,p,count_one w,hp,np,s,hs,?_⟩
  intro n x y l hn nn sn con full mx sq
  have hx := bo_signed w (bo_sum_data w data) full
  refine (bhw_box w (whole_mul w (.inl hm) hx mx) (count_mul w hn hn sq)).resolve_right ?_
  intro bad
  obtain ⟨zn,vn,ne⟩ := later n sn
  obtain ⟨bn,an',_⟩ := after n zn
  obtain ⟨rn,qn,_⟩ := ready n vn
  have moment := ok n hn nn qn con
  apply test n bn rn moment
  obtain ⟨_,_,_,_,c,_,_,_,_,_,nc,_⟩ := moment
  obtain ⟨j,d,t,u,Y,L,cross⟩ := (bzd_cross w data one hm hn nn ne nc full).mp
    (fun bound => bad (be_read w bound mx sq am_one_left))
  exact ⟨c,x,j,d,t,u,Y,L,nc,cross,high n c x j d t u Y L hn nn an' cross⟩

#print axioms BZeQuiet
#print axioms bze_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
