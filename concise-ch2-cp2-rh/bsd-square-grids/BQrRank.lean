import BQrRoom
import BQrPrime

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

/-- A single changing span and one list of marks serve throughout
    every sufficiently late square. The weights in the signed scan
    are exactly the surviving affine counts. No length occurs in the
    test on the right. -/
theorem bqr_rank (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BUIndependent Q e o A B i ↔
      ∃ C H b, rc_count Q e o b ∧
        ∀ r z t p x, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
          BACovers Q e o r t → rc_count Q e o p → ¬ SameRow Q p o → Within Q e o p z →
          BQrOuter Q e o t p → BLWeight Q e o G p x →
          ¬ CountDvd Q e o p h ∧
          ∃ m a s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
            CountRead Q e o (BVLeft Q e o A B p H) m a s ∧ SameRow Q a x := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have weights := bl_data w data
  have law := bl_reproduce w data one
  constructor
  · rintro ⟨C,chain⟩
    obtain ⟨H,pick⟩ := bv_pick chain
    obtain ⟨b,hb,nb,all⟩ := bgd_all w sol ee kc lc hA hB mask nh path pick
    refine ⟨C,H,b,hb,?_⟩
    intro r z t p x hr br rr cover hp np pz hit wx
    have prime := bqr_prime w hr rr cover hp np pz hit
    obtain ⟨miss,T,m,a,s,v,ok,first,ret,order,read,jump,av⟩ :=
      all p prime (bqr_miss w hb nb br cover prime hit)
    obtain ⟨u,gu⟩ := data.1 p hp np
    have uv := (bgd_jump w data prime gu).mp jump
    have ux := bl_prime w data one weights law prime gu wx
    exact ⟨miss,m,a,s,(rr_sign_square w sol ee ok first).mp ret,order,read,
      (an_group w).cancel ((ag_rows w (am_rev uv) am_refl am_refl).mp (an_swap w av)) ux am_refl⟩
  rintro ⟨C,H,b,hb,all⟩
  obtain ⟨r,z,p,hr,br,rr,hp,large,pz⟩ := bqr_room w hb
  obtain ⟨t,_,_,cover,only⟩ := bqr_cover w hr
  obtain ⟨x,wx⟩ := weights.1 p hp.1 hp.2.1
  obtain ⟨miss,m,a,s,pp,order,read,ax⟩ :=
    all r z t p x hr br rr cover hp.1 hp.2.1 pz ((bqr_test_prime w cover only hp).mpr large) wx
  obtain ⟨T,ok,first,_⟩ := bvi_view w sol ee hp.1 hp.2.1
  obtain ⟨u,gu⟩ := data.1 p hp.1 hp.2.1
  have ux := bl_prime w data one weights law hp gu wx
  have test : BGdTest Q e o f K L A B p (BOTotal Q e o G) C H :=
    ⟨T,m,a,s,u,ok,first,(rr_sign_square w sol ee ok first).mpr pp,order,read,
      (bgd_jump w data hp gu).mpr am_refl,
      (ag_rows w (am_rev ax) am_refl am_refl).mp (an_swap w ux)⟩
  exact ⟨C,(bv_forget w (bgd_one w sol ee kc lc hA hB mask path hp miss test)).1⟩

#print axioms bqr_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
