import BQFew
import BQCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a m s : X} {H U : X → Prop}

/-- Split the scan only when a hit is reached. The two readings
    advance on complementary hits and their counts add to the original. -/
theorem bqp_partition (w : rw_marked Q e o f M D P)
    (test : ∀ t, BQSeen Q e o H m t → U t ∨ ¬ U t)
    (read : CountRead Q e o H m a s) :
    ∃ j l k r, CountRead Q e o (fun t => H t ∧ U t) m j l ∧
      CountRead Q e o (fun t => H t ∧ ¬ U t) m k r ∧ IntrinsicSum Q j k a := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have plus := grp.reversible.toProbeSum.total
  refine read (fun p c _ => Within Q e o p m → ∃ j l k r,
    CountRead Q e o (fun t => H t ∧ U t) p j l ∧
    CountRead Q e o (fun t => H t ∧ ¬ U t) p k r ∧
    IntrinsicSum Q j k c) ?_ ?_ ⟨o,rc_null am_refl,(zero m).2⟩
  · intro x c _ xo co _ _
    exact ⟨c,o,o,o,count_read_start xo co am_refl,count_read_start xo am_refl am_refl,(zero c).2⟩
  intro x y c _ d _ hx ih xy step ym
  obtain ⟨j,l,k,r,left,right,jk⟩ := ih (within_trans w ⟨e,count_one w,xy⟩ ym)
  rcases step with ⟨hy,cd,_⟩|⟨ny,cd,_⟩
  · rcases test y ⟨rc_succ hx xy,roc_live w hx xy,ym,hy⟩ with hit|miss
    · obtain ⟨u,ju⟩ := plus j e
      obtain ⟨v,lv⟩ := plus l y
      exact ⟨u,v,k,r,count_read_next hx left xy (.inl ⟨⟨hy,hit⟩,ju,lv⟩),
        count_read_next hx right xy (.inr ⟨fun h => h.2 hit,am_refl,am_refl⟩),
        bp_swap w jk cd ju⟩
    obtain ⟨u,ku⟩ := plus k e
    obtain ⟨v,rv⟩ := plus r y
    exact ⟨j,l,u,v,count_read_next hx left xy (.inr ⟨fun h => miss h.2,am_refl,am_refl⟩),
      count_read_next hx right xy (.inl ⟨⟨hy,miss⟩,ku,rv⟩),az_rotate w jk ku cd⟩
  exact ⟨j,l,k,r,count_read_next hx left xy (.inr ⟨fun h => ny h.1,am_refl,am_refl⟩),
    count_read_next hx right xy (.inr ⟨fun h => ny h.1,am_refl,am_refl⟩),
    (ag_rows w am_refl am_refl cd).mp jk⟩

theorem bqp_empty (w : rw_marked Q e o f M D P) (read : CountRead Q e o H m a s)
    (none : ∀ t, BQSeen Q e o H m t → False) : SameRow Q a o := by
  refine read (fun p c _ => Within Q e o p m → SameRow Q c o)
    (fun _ _ _ _ co _ _ => co) ?_
    ⟨o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) m).2⟩
  intro x y _ _ _ _ hx ih xy step ym
  rcases step with ⟨hy,_⟩|⟨_,cd,_⟩
  · exact (none y ⟨rc_succ hx xy,roc_live w hx xy,ym,hy⟩).elim
  exact am_trans (am_rev cd) (ih (within_trans w ⟨e,count_one w,xy⟩ ym))

#print axioms bqp_partition
#print axioms bqp_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
