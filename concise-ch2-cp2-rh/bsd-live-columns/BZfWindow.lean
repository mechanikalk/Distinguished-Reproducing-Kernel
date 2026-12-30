import BZfCovered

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

/-- All these facts can hold together at one prime. The last two
    conditions record the actual first crossing and the signed readings
    at every prime required for it. -/
def BZfWindow (Q : X → X → Prop) (e o A B h r m p i : X) : Prop :=
  BZcMoment Q e o m r p (BODiv Q e o (BUCoeff Q e o A B h)) ∧
  ∃ x z y c j d t u a l,
    BOTotal Q e o (BODiv Q e o (BUCoeff Q e o A B h)) p x ∧
    am_mul Q e o p p z ∧ am_mul Q e o i x y ∧ IntrinsicSum Q z p y ∧
    ¬ BEBox Q e o m e p x ∧ BLWeight Q e o (BODiv Q e o (BUCoeff Q e o A B h)) p c ∧
    BZdCross Q e o p m c x j d t u a l (BODiv Q e o (BUCoeff Q e o A B h)) ∧
    ∀ q, CountPrime Q e o q → CountDvd Q e o q t →
      BZfColumn Q e o A B e p q u a (BODiv Q e o (BUCoeff Q e o A B h))

theorem bzf_window (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (avoid : BSpAvoid Q e o r p) (cover : BACovers Q e o p h)
    (two : IntrinsicSum Q e e i) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (im : Within Q e o i m) (mj : IntrinsicSum Q m e j) (jk : IntrinsicSum Q j e k)
    (kp : Within Q e o k p) :
    BZfWindow Q e o A B h r m p i := by
  have mom := bzf_covered w hA hB mask hp avoid cover hm mj jk kp
  refine ⟨mom,?_⟩
  obtain ⟨_,_,_,_,c,_,_,_,_,_,weight,_⟩ := mom
  have path : BORepeat Q e o (BUCoeff Q e o A B h) e (BODiv Q e o (BUCoeff Q e o A B h)) :=
    bo_more (bo_begin am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨x,read⟩ := (bo_sum_data w (bo_sum_data w data)).1 p hp.1 hp.2.1
  obtain ⟨z,_,sq⟩ := cd_mul w hp.1 hp.1
  have hi := rc_succ (count_one w) two
  obtain ⟨y,iy,_⟩ := am_total w (cd_axis w hi) x
  obtain ⟨zp,out⟩ := bxz_prefix w hA hB mask hp.1 hp.2.1 cover read sq two iy
  have hx := bo_signed w (bo_sum_data w data) read
  have bad : ¬ BEBox Q e o m e p x := fun box =>
    out (be_read w (byo_less w hi hm nm (count_one w) hp.1 hx im box) iy sq am_one_left)
  obtain ⟨v,d,t,u,a,l,cross⟩ :=
    (bzd_cross w data one hm hp.1 hp.2.1 hp.2.2.1 weight read).mp bad
  exact ⟨x,z,y,c,v,d,t,u,a,l,read,sq,iy,zp,bad,weight,cross,
    fun _ => bzf_cross w hA hB mask path hp.1 hp.2.1 cross⟩

#print axioms BZfWindow
#print axioms bzf_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
