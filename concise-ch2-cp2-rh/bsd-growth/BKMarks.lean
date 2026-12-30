import BKBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h j k s : X} {G : X → X → Prop}

/-- Fix one free adjoining before choosing how many points to mark.
    Every mark belongs to the new span and lies outside the old family. -/
def BKMarks (Q : X → X → Prop) (e o A B j : X) : Prop :=
  ∃ C x, BUChain Q e o A B j C ∧ BULive Q e o A B x ∧ BUFree Q e o A B C x ∧
    ∀ k, rc_count Q e o k → ∃ F, BVList Q e o A B k F ∧
      ∀ a b, F a b → BUSpan Q e o A B C x a ∧ ¬ C a

/-- Make the earlier marks in a strictly smaller span. The discarded
    generator can then be marked without repeating any abscissa. -/
theorem bk_supply (w : rw_marked Q e o f M D P) {C : X → Prop} {x : X}
    (old : BUClosed Q e o A B C) (pt : BULive Q e o A B x)
    (free : BUFree Q e o A B C x) (k : X) (hk : rc_count Q e o k) :
    ∃ F, BVList Q e o A B k F ∧ ∀ a b, F a b → BUSpan Q e o A B C x a ∧ ¬ C a := by
  refine rc_induct hk (fun i => ∀ u, BULive Q e o A B u → BUFree Q e o A B C u →
    ∃ F, BVList Q e o A B i F ∧ ∀ a b, F a b → BUSpan Q e o A B C u a ∧ ¬ C a)
    ?_ ?_ x pt free
  · exact fun _ io _ _ _ => ⟨_,bv_empty io,fun _ _ bad => bad.elim⟩
  intro i l _ ih il u live new
  have closed := bu_span w old live
  obtain ⟨v,uv,miss,no⟩ := new.2 u bu_seed new.1
  have atV := closed.1 v uv
  obtain ⟨F,list,inside⟩ := ih v atV (bu_replace new uv miss)
  have fresh : BVFresh Q F u := fun a b hit ua =>
    no ((bu_span w old atV).2.1 a u (inside a b hit).1 (am_rev ua))
  obtain ⟨y,point⟩ := live
  refine ⟨_,bv_insert list il point fresh,?_⟩
  rintro a b (hit|⟨au,_⟩)
  · exact ⟨bu_nested uv (inside a b hit).1,(inside a b hit).2⟩
  exact ⟨closed.2.1 u a bu_seed (am_rev au),fun ca => new.1 (old.2.1 a u ca au)⟩

theorem bk_marks (w : rw_marked Q e o f M D P)
    (more : BUAdvance Q e o A B j) : BKMarks Q e o A B j := by
  obtain ⟨C,x,path,pt,interval⟩ := more
  have old := (bu_closed w path).2
  have free := (bu_interval w old pt).mpr interval
  exact ⟨C,x,path,pt,free,bk_supply w old pt free⟩

/-- At any fixed layer s remove s+k marks from one adjoining. The
    remaining affine count is exactly the gap from G(p)+k to p. -/
theorem bk_margin (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (marks : BKMarks Q e o A B j) (hk : rc_count Q e o k)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) s G) :
    BVOutside Q e o (fun p => ∀ v t, G p v → IntrinsicSum Q v k t → Within Q e o t p) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have law := bu_reading w hA hB mask
  obtain ⟨_,_,_,_,_,supply⟩ := marks
  obtain ⟨l,ks⟩ := plus k s
  obtain ⟨_,list,_⟩ := supply l (count_add w hk (bo_layer w law.1 path).1 ks)
  have keep := bv_keep ((bu_mask w hA hB).2 h mask).1 nh
  refine bv_map (bv_join w keep (bv_loss w hA hB list)) ?_
  rintro p hp ⟨ph,loss⟩ v t got vk
  obtain ⟨N,grid,_⟩ := (law.2.1 p hp).1
  obtain ⟨R,⟨_,a,_,_,read,ae⟩,Rl⟩ := loss N grid
  obtain ⟨T,ep⟩ := plus e p
  obtain ⟨S,Ts⟩ := plus T s
  have Nv := (law.2.2.2 s G path).2.2.1 p N T S v hp ph grid ep Ts got
  obtain ⟨_,Rk⟩ := plus R k
  have sum := (bv_balance w (defect_assoc w Rk ks Rl) Nv Ts).mpr am_refl
  have Rt := az_rotate w Rk (an_swap w vk) sum
  exact ⟨a,(count_read_counts w read).2.1,az_difference w Rt ep (an_swap w ae)⟩

#print axioms BKMarks
#print axioms bk_supply
#print axioms bk_marks
#print axioms bk_margin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
