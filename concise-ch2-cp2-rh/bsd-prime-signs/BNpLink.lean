import BNpLive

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

/-- For the later depth test the same fixed selection on every prime
    contributing a negative charge at the earlier depth outside one cut.
    Unboundedness makes the reverse implication nonvacuous. -/
theorem bnp_link (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (later : BORepeat Q e o (BUCoeff Q e o A B h) k H)
    (mass : ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t G))) :
    (BVPick Q e o A B k C F ↔
      ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧
        ∀ d x, BNpOnly Q e o (BSpRough Q e o t G) d x → Smaller Q e o x o →
          ∃ p r, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧
            rpow_at Q e o p r d ∧ ¬ SameRow Q r o ∧ G d x ∧
            BSpSame Q e o (BUCoeff Q e o A B h) i p ∧
            (∃ u v, BGdPins Q e o f K L A B p u v) ∧
            BSpColumn Q e o A B h k F H p ∧
            BGdTest Q e o f K L A B p (BOTotal Q e o H) C F) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w (bu_law w hA hB hh)
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have data := (bo_layer w src path).2
  have test := bgd_pick (C := C) (F := F) w sol ee kc lc hA hB mask nh later
  constructor
  · intro pick
    have cols := bsp_marked w hA hB mask nh later (bv_forget w pick).2.1
    obtain ⟨t,ht,nt,both⟩ := bv_join w (test.1.mp pick) cols
    refine ⟨t,ht,nt,?_⟩
    intro d x read neg
    obtain ⟨p,r,hp,keep,pow,nr,dx,same⟩ := bnp_support w src unit path read neg
    obtain ⟨⟨_,pins,seen⟩,col⟩ := both p hp keep
    exact ⟨p,r,hp,keep,pow,nr,dx,same,pins,col,seen⟩
  rintro ⟨t,ht,nt,all⟩
  obtain ⟨d,x,_,_,read,neg⟩ := bnp_live w (bnp_only w (bsp_rough_data w data ht nt)) (mass t ht nt)
  obtain ⟨p,_,hp,_,_,_,_,_,_,col,seen⟩ := all d x read neg
  exact test.2.mpr ⟨p,hp,col.1,seen⟩

#print axioms bnp_link
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
