import BFrLoss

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

/-- The two late bounds together are equivalent to one negative
    entry, on the actual layer at any depth. -/
theorem bfr_fraction (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    (∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d x ∧ Smaller Q e o x o) ↔
    ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧
      ¬ SameRow Q v o ∧ BClOften Q e o G u v := by
  constructor
  · rintro ⟨n,x,hn,nn,nx,neg⟩
    have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
    have one := bk_unit w (bu_start am_refl am_refl) path
    have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
    obtain ⟨p,j,d,m,y,block,dy,ny⟩ := bnp_power_pick w data one fac hn nn nx neg
    obtain ⟨_,_,_,_,_,pd,_⟩ := bx_block_info w block
    exact bfr_loss w hA hB mask nh path block.1 block.2.2.1 pd dy ny
  rintro ⟨u,v,hu,nu,_,_,often⟩
  refine (bng_growth w hA hB mask nh path).1.mpr ⟨u,hu,nu,?_⟩
  intro b hb
  obtain ⟨m,a,x,c,r,t,_,hm,nm,bm,loss,mm,uc,_,rt,_⟩ := often b hb
  exact ⟨m,c,r,t,a,x,hm,nm,bm,loss,mm,uc,rt⟩

/-- Either of the two signs may dominate at the supplied endpoint.
    The same cut has nonzero loss on every preceding layer,
    each of which also has simultaneous peaks. -/
theorem bfr_earlier (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (loss : BClLoss Q e o G m a x c) (nc : ¬ SameRow Q c o)
    (earlier : BORepeat Q e o (BUCoeff Q e o A B h) j H) (ji : Within Q e o j i) :
(∀ a x c, BClLoss Q e o H m a x c → ¬ SameRow Q c o) ∧
    ∃ u v, rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o v ∧
      ¬ SameRow Q v o ∧ BClOften Q e o H u v := by
  have data := (bu_reading w hA hB mask).1
  have one := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨d,y,hd,nd,dm,dy,neg⟩ := (bng_cut w (bo_layer w data path).2 one hm nm loss).mp nc
  obtain ⟨l,t,hl,nl,ld,lt,nt⟩ := bul_down w data path earlier ji hd nd dy neg
  refine ⟨?_,(bfr_fraction w hA hB mask nh earlier).mp ⟨l,t,hl,nl,lt,nt⟩⟩
  intro r z v prev
  have start := bk_unit w (bu_start am_refl am_refl) earlier
  exact (bng_cut w (bo_layer w data earlier).2 start hm nm prev).mpr
    ⟨l,t,hl,nl,within_trans w (divisor_within w hl nd ld) dm,lt,nt⟩

#print axioms bfr_fraction
#print axioms bfr_earlier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
