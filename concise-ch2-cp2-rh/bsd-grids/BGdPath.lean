import BGdCell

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

/-- At each step take one qualifying cell still present, and test
    freedom over the current span. The number of steps is unspecified. -/
def BGdPath (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B p m : X) (C : X → Prop) (F : X → X → Prop) : Prop :=
  ∀ R : (X → Prop) → (X → X → Prop) → Prop, R (fun _ => False) (fun _ _ => False) →
    (∀ H U x y, R H U → BGdCell Q e o f K L A B p m x y →
      (∀ t, BVCell Q e o p x y t → ¬ BVMarked Q e o p U t) →
      BUFree Q e o A B H x →
      R (BUSpan Q e o A B H x) (BVInsert Q U x y)) → R C F

/-- For a given ordered selection, the same prime and returned
    square work for the entire chain. Keep the very same marks. -/
theorem bgd_path (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (pick : BVPick Q e o A B i C F) :
    BVOutside Q e o (fun p => ∀ m, am_mul Q e o p p m →
      BGdPath Q e o f K L A B p m C F) := by
  refine (pick (fun j H U => BVPick Q e o A B j H U ∧
    BVOutside Q e o (fun p => ∀ m, am_mul Q e o p p m →
      BGdPath Q e o f K L A B p m H U)) ?_ ?_).2
  · exact fun j jo =>
      ⟨fun _ start _ => start j jo,bv_all w (fun _ _ _ _ _ start _ => start)⟩
  rintro j k H U x y ⟨old,prev⟩ jk pt free
  obtain ⟨chain,marks,sub⟩ := bv_forget w old
  have fresh : BVFresh Q U x := fun a b hit xa =>
    free.1 ((bu_closed w chain).2.2.1 a x (sub a b hit) (am_rev xa))
  refine ⟨fun R start step => step j k H U x y (old R start step) jk pt free,
    bv_map (bv_join w prev (bv_join w (bgd_seen w kc lc hA hB pt)
      (bv_avoid w marks pt.1 fresh))) ?_⟩
  rintro p _ ⟨prior,seen,avoid⟩ m pp R start step
  exact step H U x y (prior m pp R start step) (seen m pp) (avoid y) free

/-- Reconstruct a selection from a single grid. Its length is
    exactly the loss from the original tally at this prime. -/
theorem bgd_chain (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (pp : am_mul Q e o p p m) (path : BGdPath Q e o f K L A B p m C F)
    (grid : BUCount Q e o A B p N) :
    ∃ i r, BVPick Q e o A B i C F ∧ BVTally Q e o A B p F r ∧ IntrinsicSum Q r i N := by
  refine path (fun H U => ∃ i r, BVPick Q e o A B i H U ∧
    BVTally Q e o A B p U r ∧ IntrinsicSum Q r i N)
    ⟨o,N,fun _ start _ => start o am_refl,bv_first grid,(rc_add_zero w am_refl).mpr am_refl⟩ ?_
  rintro H U x y ⟨i,r,old,⟨l,a,s,sq,read,ae⟩,ri⟩ found avoid free
  have pt := bgd_point w kc lc hA hB hp found
  obtain ⟨_,_,t,_,_,_,_,_,_,_,_,cell,⟨ht,nt,tm,hit⟩,_⟩ := found
  have seen : BQSeen Q e o (BVLeft Q e o A B p U) l t := by
    obtain ⟨d,hd,td⟩ := tm
    exact ⟨ht,nt,⟨d,hd,(ag_rows w am_refl am_refl (am_congr w pp sq am_refl am_refl)).mp td⟩,
      (bb_hit w kc lc).mp hit,avoid t cell⟩
  obtain ⟨b,z,rest,be⟩ := bt_take w read (fun _ _ => bv_left_move w) seen
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  exact ⟨j,a,fun R start step => step i j H U x y (old R start step) ij pt free,
    ⟨l,b,z,sq,bv_scan rest (bv_cut w hp sq cell),be⟩,az_rotate w ae (an_swap w ij) ri⟩

theorem bgd_index (w : rw_marked Q e o f M D P) (pick : BVPick Q e o A B i C F)
    (ij : SameRow Q i j) : BVPick Q e o A B j C F := by
  refine pick (fun a H U => ∀ b, SameRow Q a b → BVPick Q e o A B b H U)
    (fun _ ao b ab _ start _ => start b (am_trans (am_rev ab) ao)) ?_ j ij
  intro a b H U x y prev ab pt free c bc R start step
  exact step a c H U x y (prev a am_refl R start step)
    ((ag_rows w am_refl am_refl bc).mp ab) pt free

#print axioms BGdPath
#print axioms bgd_path
#print axioms bgd_chain
#print axioms bgd_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
