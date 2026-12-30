import BGeShift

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

theorem bge_keep (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (ok : BFsTest Q e o C)
    (agree : BOAgree Q e o F G) (rate : BGeRead Q e o C G a b) :
    BGeRead Q e o C F a b := by
  refine bge_agree w (bfs_keep w data ok) ?_ rate
  rintro n x y hn nn (⟨yes,fx⟩|⟨no,xo⟩) right
  · exact agree n x y hn nn fx (right.resolve_right (fun bad => bad.1 yes)).2
  exact am_trans xo (am_rev (right.resolve_left (fun bad => no bad.1)).2)

/-- When the prime divides the mask the original row already omits its multiples. -/
theorem bge_omit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (ok : BFsTest Q e o C)
    (back : BORepeat Q e o (BSpCut Q e o p (BUCoeff Q e o A B h)) i W)
    (hit : CountDvd Q e o p h) (rate : BGeRead Q e o C W a b) :
    BGeRead Q e o C G a b := by
  have law := bu_law w hA hB ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w law
  have cut := bsp_cut_data w src hp
  refine bge_keep w (bo_layer w cut back).2 ok
    ((bo_layers w src cut path back am_refl).mpr ?_) rate
  rintro n x y hn nn nx (⟨pn,yo⟩|⟨_,ny⟩)
  · exact am_trans (bu_omit w law hp hit pn nx) (am_rev yo)
  exact src.2.2 _ _ _ _ hn nn am_refl nx ny

/-- The multiplier at a retained prime uses the projective count of the same equation. -/
theorem bge_prime (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (ok : BFsTest Q e o C) (stable : BFsStable Q e o p C)
    (back : BORepeat Q e o (BSpCut Q e o p (BUCoeff Q e o A B h)) i W)
    (keep : ¬ CountDvd Q e o p h) (hN : rc_count Q e o N)
    (cnt : BUCount Q e o A B p N) (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (Nb : am_mul Q e o N b u) (ap : am_mul Q e o a p v)
    (rate : BGeRead Q e o C W a b) : BGeRead Q e o C G v u := by
  obtain ⟨hh,⟨q,two,_,qh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have src := (bu_reading w hA hB mask).1
  have cut := bsp_cut_data w src hp
  have odd : ¬ SameRow Q p q := fun pq => keep (cd_move w qh (am_rev pq) am_refl)
  obtain ⟨j,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  obtain ⟨l,fp,Nt⟩ := bu_prime w hp hN cnt keep ep
  obtain ⟨box,col⟩ := bfs_column w hA hB hh hp keep fp
  have hl := be_integer w box
  obtain ⟨I,other,rel⟩ := be_walk w src cut hp.1 hp.2.1 hl col path
  have agree := (bo_layers w cut cut other back am_refl).mpr
    (fun n _ _ hn nn => cut.2.2 n n _ _ hn nn am_refl)
  have rateI := bge_keep w (bo_layer w cut back).2 ok agree rate
  have left := bfs_keep w (bo_layer w src path).2 ok
  have right := bfs_keep w (bo_layer w cut other).2 ok
  have fr := be_pass w left right hp.1 hp.2.1 hl (bfs_filter w hp hl ok stable rel)
  exact bge_restore w (bo_repeat_data w left) (bo_repeat_data w right)
    hp two odd box hN ep Nt fr ha hb Nb ap rateI

#print axioms bge_keep
#print axioms bge_omit
#print axioms bge_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
