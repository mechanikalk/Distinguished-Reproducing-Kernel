import BGdPath
import BGdJump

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

/-- Keep the original view, square, grid and signed totals. After
    the selected cells are removed, compare the remaining affine
    count with the second difference of H at p. No depth occurs. -/
def BGdTest (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B p : X) (H : X → X → Prop) (C : X → Prop) (F : X → X → Prop) : Prop :=
  ∃ T m a s v, SameViews Q T ∧ (∀ b, T e b ↔ Q p b) ∧ RRReads Q e m T ∧
    BGdPath Q e o f K L A B p m C F ∧
    CountRead Q e o (BVLeft Q e o A B p F) m a s ∧
    BGdJump Q e o H p v ∧ IntrinsicSum Q a v p

/-- A prescribed selection passes on every grid outside one finite
    exception. The comparison uses the double totals with no omissions
    added to the input. -/
theorem bgd_all (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (layer : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (pick : BVPick Q e o A B i C F) :
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
      BGdTest Q e o f K L A B p (BOTotal Q e o G) C F) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 layer).2
  have fit := (bv_fit w hA hB mask nh (bv_forget w pick).2.1 layer).mpr am_refl
  have keep := bv_keep ((bu_mask w hA hB).2 h mask).1 nh
  refine bv_map (bv_join w keep (bv_join w (bgd_path w kc lc hA hB pick) fit)) ?_
  rintro p hp ⟨ph,path,r,⟨m,a,s,pp,read,ae⟩,rule⟩
  obtain ⟨T,ok,first,_⟩ := bvi_view w sol ee hp.1 hp.2.1
  obtain ⟨v,gv⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨l,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  obtain ⟨b,av⟩ := (an_group w).reversible.toProbeSum.total a v
  have bp := (an_group w).cancel (an_swap w (bp_swap w ae (rule v l gv ep) av)) ep am_refl
  exact ⟨ph,T,m,a,s,v,ok,first,(rr_sign_square w sol ee ok first).mpr pp,path m pp,read,
    (bgd_jump w data hp gv).mpr am_refl,(ag_rows w am_refl am_refl bp).mp av⟩

/-- The same span and the same signed marks are recovered from a
    single passing grid. No choice of a length is needed. -/
theorem bgd_one (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (layer : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (test : BGdTest Q e o f K L A B p (BOTotal Q e o G) C F) :
    BVPick Q e o A B i C F := by
  obtain ⟨T,m,a,s,v,ok,first,ret,path,read,jump,av⟩ := test
  have pp := (rr_sign_square w sol ee ok first).mp ret
  have law := bu_reading w hA hB mask
  have level := law.2.2.2 i G layer
  obtain ⟨N,grid,_⟩ := (law.2.1 p hp).1
  obtain ⟨j,r,pick,rest,rj⟩ := bgd_chain w kc lc hA hB hp pp path grid
  obtain ⟨u,gu⟩ := level.1.1 p hp.1 hp.2.1
  have uv := (bgd_jump w level.1 hp gu).mp jump
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,ep⟩ := plus e p
  obtain ⟨b,li⟩ := plus l i
  obtain ⟨c,ae⟩ := plus a e
  have tall : BVTally Q e o A B p F c := ⟨m,a,s,pp,read,ae⟩
  have ru := (ag_rows w (bv_single w tall rest) (am_rev uv) am_refl).mp
    (bp_swap w av (an_swap w ep) ae)
  exact bgd_index w pick ((bv_balance w rj (level.2.2.1 p N l b u hp ph grid ep li gu) li).mp ru)

#print axioms BGdTest
#print axioms bgd_all
#print axioms bgd_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
