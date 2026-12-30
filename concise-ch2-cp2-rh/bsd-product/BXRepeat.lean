import BQReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f g h j k p q t x y z : X}

/-- Keep the preceding reading and its count when separating
    the last step from a nonempty repetition. -/
theorem bx_repeat_cases (left : BQRepeat Q e o p z j x h) :
    (SameRow Q j o ∧ SameRow Q x e ∧ SameRow Q h e) ∨
      ∃ a u i, rc_count Q e o a ∧ BQRepeat Q e o p z a u i ∧
        IntrinsicSum Q a e j ∧ NormStep Q e o z p u i x h := by
  refine (left (fun b y g => rc_count Q e o b ∧ BQRepeat Q e o p z b y g ∧
    ((SameRow Q b o ∧ SameRow Q y e ∧ SameRow Q g e) ∨
      ∃ a u i, rc_count Q e o a ∧ BQRepeat Q e o p z a u i ∧
        IntrinsicSum Q a e b ∧ NormStep Q e o z p u i y g)) ?_ ?_).2.2
  · intro a ao
    exact ⟨rc_null ao,fun _ start _ => start a ao,.inl ⟨ao,am_refl,am_refl⟩⟩
  rintro a b u i v l ⟨ha,old,_⟩ ab next
  exact ⟨rc_succ ha ab,fun S start step => step a b u i v l (old S start step) ab next,
    .inr ⟨a,u,i,ha,old,ab,next⟩⟩

/-- Changing the names of both parameters and of the final count
    preserves the same two output representatives. -/
theorem bx_repeat_move (w : rw_marked Q e o f M D P)
    (left : BQRepeat Q e o p z j x h)
    (pq : SameRow Q p q) (zt : SameRow Q z t) (jk : SameRow Q j k) :
    BQRepeat Q e o q t k x h := by
  refine left (fun a u i => ∀ b, SameRow Q a b → BQRepeat Q e o q t b u i) ?_ ?_ k jk
  · intro a ao b ab
    exact fun _ start _ => start b (am_trans (am_rev ab) ao)
  rintro a b u i v l ih ab ⟨r,s,zu,ir,pu,sl⟩ c bc
  exact fun S start step => step a c u i v l (ih a am_refl S start step)
    ((ag_rows w am_refl am_refl bc).mp ab)
    ⟨r,s,am_move w zu zt am_refl am_refl,ir,am_move w pu pq am_refl am_refl,sl⟩

/-- Successor cancellation aligns the preceding counts. The common
    column update then preserves agreement of both output rows. -/
theorem bx_repeat_unique (w : rw_marked Q e o f M D P)
    (left : BQRepeat Q e o p z j x h) (right : BQRepeat Q e o q t k y g)
    (pq : SameRow Q p q) (zt : SameRow Q z t) (jk : SameRow Q j k) :
    SameRow Q x y ∧ SameRow Q h g := by
  have other := bx_repeat_move w right (am_rev pq) (am_rev zt) (am_rev jk)
  refine (left (fun a u i => rc_count Q e o a ∧
    ∀ v l, BQRepeat Q e o p z a v l → SameRow Q u v ∧ SameRow Q i l) ?_ ?_).2 y g other
  · intro a ao
    refine ⟨rc_null ao,?_⟩
    intro v l run
    rcases bx_repeat_cases run with ⟨_,ve,le⟩|⟨_,_,_,hb,_,ba,_⟩
    · exact ⟨am_rev ve,am_rev le⟩
    exact (roc_live w hb ba ao).elim
  rintro a b u i v l ⟨ha,ih⟩ ab step
  refine ⟨rc_succ ha ab,?_⟩
  intro r s run
  rcases bx_repeat_cases run with ⟨bo,_⟩|⟨c,d,m,_,old,cb,next⟩
  · exact (roc_live w ha ab bo).elim
  have ca := rc_injective w cb ab am_refl
  obtain ⟨ud,im⟩ := ih d m (bx_repeat_move w old am_refl am_refl ca)
  exact hj_step_unique w step next ud im

#print axioms bx_repeat_cases
#print axioms bx_repeat_move
#print axioms bx_repeat_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
