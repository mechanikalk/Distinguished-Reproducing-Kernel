import BRootZero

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

/-- A common first output transports every tally, even when the
    second outputs differ. -/
theorem broot_tally (w : rw_marked Q e o f M D P)
    (left : BARead Q e o A B p F a u) (right : BARead Q e o A B p H b v)
    (ab : SameRow Q a b) (hit : BVTally Q e o A B p F N) : BVTally Q e o A B p H N := by
  obtain ⟨m,c,s,pp,read,ce⟩ := hit
  have cb := am_trans (ba_single w ⟨m,pp,read⟩ left).1 ab
  obtain ⟨n,nn,other⟩ := right
  exact ⟨n,b,v,nn,other,(ag_rows w cb am_refl am_refl).mp ce⟩

/-- The same discrepancy and the same clearing work after transport. -/
theorem broot_match (same : ∀ N, BVTally Q e o A B p F N → BVTally Q e o A B p H N)
    (hit : BLongAt Q e o A B F G p) : BLongAt Q e o A B H G p := by
  obtain ⟨c,N,r,n,t,m,l,E,v,u,δ,tally,rest⟩ := hit
  exact ⟨c,N,r,n,t,m,l,E,v,u,δ,same N tally,rest⟩

/-- Keep the two outputs of each scan. The common omission is fixed
    before the reading G. It works at all depths simultaneously. -/
theorem broot_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x y) (root : BUPoint Q e o A B a o) (ne : ¬ SameRow Q x a) :
    BVOutside Q e o (fun p =>
      ∃ b c u v, BARead Q e o A B p (BVInsert Q (fun _ _ => False) x y) b u ∧
        BARead Q e o A B p (BVInsert Q (fun _ _ => False) a o) c v ∧
        SameRow Q b c ∧ ¬ SameRow Q u v ∧
        (∀ N, BVTally Q e o A B p (BVInsert Q (fun _ _ => False) x y) N ↔
          BVTally Q e o A B p (BVInsert Q (fun _ _ => False) a o) N) ∧
        ∀ G, BLongAt Q e o A B (BVInsert Q (fun _ _ => False) x y) G p ↔
          BLongAt Q e o A B (BVInsert Q (fun _ _ => False) a o) G p) := by
  have both := ba_two w hA hB (bv_empty (s:=o) am_refl)
    pt (fun _ _ h => h.elim) root (fun _ _ h => h.elim)
  refine bv_map both ?_
  rintro p _ ⟨b,c,u,v,left,right,bc,eq⟩
  have go := fun N => broot_tally (N:=N) w left right bc
  have back := fun N => broot_tally (N:=N) w right left (am_rev bc)
  exact ⟨b,c,u,v,left,right,bc,fun uv => ne (eq.mp uv).1,
    fun N => ⟨go N,back N⟩,fun _ => ⟨broot_match go,broot_match back⟩⟩

/-- Every single mark at depth one passes the residue test. -/
theorem broot_one (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (pt : BUPoint Q e o A B x y)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) e G) :
    BVOutside Q e o (BLongAt Q e o A B (BVInsert Q (fun _ _ => False) x y) G) := by
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have list := bcu_insert (bcu_empty am_refl) step pt (fun _ _ h => h.elim)
  exact (blong_length w hA hB mask nh list path).mpr am_refl

/-- Requiring the local test and smallness for each proposed point
    would be too strong. This does not decide the existential rank test. -/
theorem broot_each (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (pt : BUPoint Q e o A B x y) (free : BUFree Q e o A B (fun _ => False) x)
    (root : BUPoint Q e o A B a o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) e G) :
    ¬ (∀ u v, BUPoint Q e o A B u v →
        (BUFree Q e o A B (fun _ => False) u ↔
          BVOutside Q e o (BLongAt Q e o A B (BVInsert Q (fun _ _ => False) u v) G) ∧
          BOThin Q e o G)) := by
  intro all
  have thin := ((all x y pt).mp free).2
  exact (broot_stop w hA hB mask nh root).2
    ((all a o root).mpr ⟨broot_one w hA hB mask nh root path,thin⟩)

#print axioms broot_tally
#print axioms broot_match
#print axioms broot_pair
#print axioms broot_one
#print axioms broot_each
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
