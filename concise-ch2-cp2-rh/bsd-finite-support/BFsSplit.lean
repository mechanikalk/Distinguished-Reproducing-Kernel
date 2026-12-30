import BFsBase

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

/-- If the prime support is empty, the only positive retained index is
    the unit. Both scans therefore agree with the stopped all-ones row. -/
theorem bfs_unit (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (one : F e e) (te : SameRow Q t e) :
    BOThin Q e o (BFsKeep Q o (BFsInside Q e o t) F) := by
  have keep := bsz_keep w (ba_ones w) (ba_ones w)
  have start : BSzKeep Q e o (BAOnes Q e) (BAOnes Q e) e e :=
    .inl ⟨⟨o,⟨o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1,
      bo_start am_refl am_refl⟩,am_refl⟩,am_refl⟩
  have agree : BOAgree Q e o (BFsKeep Q o (BFsInside Q e o t) F)
      (BSzKeep Q e o (BAOnes Q e) (BAOnes Q e)) := by
    intro n x y hn nn nx ny
    rcases hs_row_cases w n e with ne|other
    · have inside : BFsInside Q e o t n := fun _ _ hit =>
        cd_move w hit am_refl (am_trans ne (am_rev te))
      have fx := (nx.resolve_right (fun no => no.1 inside)).2
      exact am_trans (data.2.2 n e x e hn nn ne fx one)
        (am_rev (keep.2.2 n e y e hn nn ne ny start))
    obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn other
    have outside : ¬ BFsInside Q e o t n := by
      intro support
      obtain ⟨_,hr,pr⟩ := cd_move w (support p hp pn) am_refl te
      exact hp.2.2.1 (factor_one w hp.1 hr pr).1
    have xo := (nx.resolve_left (fun yes => outside yes.1)).2
    have yo := (ny.resolve_left (fun yes => other (bsz_first w hn nn yes.1))).2
    exact am_trans xo (am_rev yo)
  refine bo_thin w keep ?_ (bsz_small w (bin_begin am_refl)).2
  intro n x y _ _ nx ny
  exact am_rev (bo_forward w (bo_sum_data w keep)
    (fun _ _ _ _ _ => bo_forward w keep agree) ny nx)

/-- The two readings add to the original at each positive index. -/
theorem bfs_add (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ok : BFsTest Q e o C) :
    ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      BFsKeep Q o C F n x → BFsKeep Q o (fun u => ¬ C u) F n y → F n z →
        IntrinsicSum Q x y z := by
  intro n x y z hn nn nx ny nz
  rcases ok.1 n hn nn with yes|no
  · have fx := (nx.resolve_right (fun bad => bad.1 yes)).2
    have yo := (ny.resolve_left (fun bad => bad.1 yes)).2
    exact (rc_add_zero w yo).mpr (data.2.2 n n x z hn nn am_refl fx nz)
  have xo := (nx.resolve_left (fun bad => no bad.1)).2
  have fy := (ny.resolve_right (fun bad => bad.1 no)).2
  exact an_swap w ((rc_add_zero w xo).mpr (data.2.2 n n y z hn nn am_refl fy nz))

theorem bfs_neg (ok : BFsTest Q e o C) : BFsTest Q e o (fun n => ¬ C n) := by
  constructor
  · intro n hn nn
    rcases ok.1 n hn nn with yes|no
    · exact .inr (fun h => h yes)
    exact .inl no
  intro n m hn nn nm
  have eq := ok.2 n m hn nn nm
  exact ⟨fun a b => a (eq.mpr b),fun a b => a (eq.mp b)⟩

/-- The complementary tests partition each original entry. Removing
    the retained entries preserves thinness when their totals are thin. -/
theorem bfs_split (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ok : BFsTest Q e o C) (left : BOData Q e o (BFsKeep Q o C F))
    (right : BOData Q e o (BFsKeep Q o (fun n => ¬ C n) F))
    (part : BOThin Q e o (BFsKeep Q o C F)) :
    BOThin Q e o F ↔ BOThin Q e o (BFsKeep Q o (fun n => ¬ C n) F) := by
  exact (bin_thin w left right data (bfs_add w data ok) part).symm

#print axioms bfs_unit
#print axioms bfs_add
#print axioms bfs_neg
#print axioms bfs_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
