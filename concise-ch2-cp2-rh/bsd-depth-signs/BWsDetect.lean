import BWsWindow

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

/-- A single candidate passes on common negative columns outside
    every finite exclusion exactly when it is an actual point. -/
theorem bws_detect (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (thin : BOThin Q e o G) (hx : ZRational Q e o x) (hy : ZRational Q e o y) :
    BUPoint Q e o A B x y ↔
      ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
          BSpSame Q e o (BUCoeff Q e o A B h) i p ∧ BUProbe Q e o A B p x y := by
  obtain ⟨z,err,d,u,hd,nd,hu,dz⟩ := bu_clear w hA hB hx hy
  obtain ⟨r,uu,_⟩ := am_total w (am_star_axis w (whole_real w hu)) u
  have hr := whole_square w hu uu
  obtain ⟨b,dr⟩ := (an_group w).reversible.toProbeSum.total d r
  have hb := count_add w hd hr dr
  have db : Within Q e o d b := ⟨r,hr,dr⟩
  have rb : Within Q e o r b := ⟨d,hd,an_swap w dr⟩
  constructor
  · intro pt t ht nt
    obtain ⟨s,hs,ns,ok,mass,_⟩ := bws_window w hA hB mask nh path thin ht nt hb
    have data := (bu_reading w hA hB mask).1
    have src := (bo_layer w data path).2
    obtain ⟨j,v,_,_,read,neg⟩ := bnp_live w (bnp_only w (bsp_rough_data w src hs ns)) mass
    obtain ⟨p,_,hp,miss,_,_,_,same⟩ :=
      bnp_support w data (bu_start am_refl am_refl) path read neg
    obtain ⟨pt',ph,check⟩ := ok p hp miss
    exact ⟨p,hp,pt',ph,same,(check x y z d u r hx hy err hd nd hu dz uu db rb).mpr pt⟩
  intro all
  obtain ⟨s,hs,ns,ok,_,_⟩ := bws_window w hA hB mask nh path thin (count_one w) (am_one_live w) hb
  obtain ⟨p,hp,miss,_,_,hit⟩ := all s hs ns
  exact ((ok p hp miss).2.2 x y z d u r hx hy err hd nd hu dz uu db rb).mp hit

#print axioms bws_detect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
