import BCrWindow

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

/-- The same magnification works before any supported d or endpoint
    has been specified. It also covers zero entries. -/
theorem bcr_align (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧
      ∀ a p n, rc_count Q e o a → IntrinsicSum Q e e p → IntrinsicSum Q a p n →
      ∀ d x N v, rc_count Q e o d → ¬ SameRow Q d o →
        (∀ q, CountPrime Q e o q → CountDvd Q e o q d → CountDvd Q e o q t) →
        am_mul Q e o d n x → rc_count Q e o N → ¬ SameRow Q N o → Within Q e o x N →
        BOTotal Q e o (BSlSlice Q e o d t G) N v →
        (∀ r u, rc_count Q e o r → Within Q e o a r → BENear Q e o d N r →
          BOTotal Q e o (BSpRough Q e o t G) r u → BEBox Q e o j e r u) →
        BEBox Q e o m e N v := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB hh path
  obtain ⟨c,hc,nc,localBox⟩ := bgr_local w hA hB hh path
  obtain ⟨k,hk,nk,bound⟩ := bcr_support w data one fac hc nc localBox ht nt
  obtain ⟨j,hj,km⟩ := cd_mul w hk hm
  refine ⟨j,hj,aq_live w km nk nm,?_⟩
  intro a p n ha two ap d x N v hd nd dt dn hN nN xn hit test
  obtain ⟨r,dr⟩ := data.1 d hd nd
  obtain ⟨s,_,kd⟩ := cd_mul w hk hd
  exact bcr_window w data one fac hd nd ht nt dt hk nk hm km dr kd
    (bound d r s hd nd dt dr kd) hN nN
    (fun i u hi near => test i u hi (bcr_lower w hd nd ha two ap dn xn hi near) near) hit

#print axioms bcr_align
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
