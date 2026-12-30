import BKrIdentity
import BKrOften
import BCdForced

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Under a fade at any later depth the *actual* complementary
    total identifies the earlier column. One fixed exclusion works
    independently of which later depth supplied the comparisons. -/
def BKrOnly (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H →
    ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o s t →
    ∀ q l, IntrinsicSum Q i e q → Within Q e o q l →
    BOFades Q e o (BUCoeff Q e o A B h) l →
    (SameRow Q i j ↔ ∃ m, rc_count Q e o m ∧ ∀ b, rc_count Q e o b →
      ∃ n x y r u v a c, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x ∧
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t H))) n y ∧
        BCdRest Q e o t G n r ∧
        BOTotal Q e o (BODiv Q e o (BSpRough Q e o t G)) n a ∧
        IntrinsicSum Q x r a ∧ IntrinsicSum Q y r c ∧
        am_mul Q e o n n u ∧ am_mul Q e o m u v ∧ Box Q e o a v ∧ Box Q e o c v)

theorem bkr_only (w : rw_marked Q e o f M D P) (identity : BKrIdentity Q e o) :
    BKrOnly Q e o := by
  intro A B h hA hB mask nh i G first j H last
  obtain ⟨s,hs,ns,rule⟩ := identity A B h hA hB mask nh i G first j H last
  refine ⟨s,hs,ns,?_⟩
  intro t ht nt st q l iq ql fade
  constructor
  · intro ij
    have base := (bu_reading w hA hB mask).1
    have data := (bo_layer w base first).2
    have out := (bo_layer w base last).2
    have eq := (bo_layers w base base first last ij).mpr
      (fun n _ _ hn nn => base.2.2 n n _ _ hn nn am_refl)
    have often := bkr_often w hA hB mask nh first ht nt iq ql fade
    refine ⟨e,count_one w,?_⟩
    intro b hb
    obtain ⟨n,hn,nn,bn,small⟩ := often b hb
    obtain ⟨r,rest⟩ := bcd_rest w data ht nt hn
    obtain ⟨a,x,full,part,xr⟩ := bcd_parts w data ht nt hn rest
    have dst := bnp_only w (bsp_rough_data w out ht nt)
    obtain ⟨y,other⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w dst)) (rc_null am_refl) hn
    have xy := bkr_agree w data out eq ht nt n x y hn nn part other
    obtain ⟨u,_,nu⟩ := cd_mul w hn hn
    have box := small a u full nu
    exact ⟨n,x,y,r,u,u,a,a,hn,nn,bn,part,other,rest,full,xr,
      (ag_rows w xy am_refl am_refl).mp xr,nu,am_one_left,box,box⟩
  rintro ⟨m,hm,late⟩
  refine (rule t ht nt st).mpr ⟨m,hm,?_⟩
  intro b hb
  obtain ⟨n,x,y,r,u,v,a,c,hn,nn,bn,left,right,_,_,both⟩ := late b hb
  exact ⟨n,x,y,r,u,v,a,c,hn,nn,bn,left,right,both⟩

#print axioms BKrOnly
#print axioms bkr_only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
