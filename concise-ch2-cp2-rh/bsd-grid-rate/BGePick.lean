import BGeSingle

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

/-- The proposed denominator adds all i marks and the point at infinity
    to the remaining affine count. Its excess is exactly the missed marks. -/
theorem bge_misses (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (list : BCeList Q e o r i F) (grid : BUCount Q e o A B p N)
    (read : BARead Q e o A B p F a s) (ai : IntrinsicSum Q a i j)
    (je : IntrinsicSum Q j e d) :
    ∃ m b v, am_mul Q e o p p m ∧ CountRead Q e o (BCeMiss Q e o A B p F) m b v ∧
      IntrinsicSum Q N b d ∧ (SameRow Q b o ↔ ∀ x y, F x y → BUPoint Q e o A B x y) := by
  obtain ⟨m,c,u,pp,all,ce⟩ := grid
  obtain ⟨l,k,t,b,v,rest,miss,lk,lb⟩ :=
    bce_split w (be_integer w ar) (be_integer w br) hp hr wide list pp all
  have la := (ag_rows w am_refl (ba_single w rest read).1 am_refl).mp lk
  have cb := defect_assoc w (an_swap w la) lb ai
  exact ⟨m,b,v,pp,miss,bp_swap w cb je ce,bce_zero w hr ar br hp wide pp list miss⟩

/-- A list matches the prime contribution precisely when all its
    marks are actual points. There is no span condition in this test. -/
theorem bge_points (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h) (wide : BCeWide Q e o r p)
    (list : BCeList Q e o r i F)
    (read : BARead Q e o A B p F a s) (ai : IntrinsicSum Q a i j)
    (je : IntrinsicSum Q j e d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G) (ki : IntrinsicSum Q k e i)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e p)
    (pv : rpow_at Q e o p i v) (ly : rpow_at Q e o l k y) (dy : am_mul Q e o d y u) :
    (∀ x y, F x y → BUPoint Q e o A B x y) ↔
      BGeRead Q e o (BFsInside Q e o p) G v u := by
  have hA := be_integer w ar
  have hB := be_integer w br
  obtain ⟨N,grid,hN,same⟩ := bu_count w hA hB hp
  obtain ⟨_,b,_,_,miss,Nb,zero⟩ :=
    bge_misses w hr ar br hp wide list grid read ai je
  have hd := count_add w hN (count_read_counts w miss).2.1 Nb
  have test := bge_exact w hA hB mask path ki hp ph hl le pv ly hd dy
  constructor
  · intro pts
    have bo := zero.mpr pts
    have Nd := (rc_add_zero w bo).mp Nb
    obtain ⟨m,c,t,pp,all,ce⟩ := grid
    exact test.mpr ⟨m,c,t,pp,all,(ag_rows w am_refl am_refl Nd).mp ce⟩
  intro rate
  have dN := am_rev (same p d am_refl (test.mp rate))
  have bo := (an_group w).cancel ((ag_rows w am_refl am_refl dN).mp Nb)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) N).2 am_refl
  exact zero.mp bo

/-- The span condition and the reading together recover the pick. -/
theorem bge_pick (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h) (wide : BCeWide Q e o r p)
    (trial : BCeTrial Q e o A B i C F)
    (inside : ∀ x y, F x y → BCeIn Q e o r x y)
    (read : BARead Q e o A B p F a s) (ai : IntrinsicSum Q a i j)
    (je : IntrinsicSum Q j e d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G) (ki : IntrinsicSum Q k e i)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e p)
    (pv : rpow_at Q e o p i v) (ly : rpow_at Q e o l k y) (dy : am_mul Q e o d y u) :
    BVPick Q e o A B i C F ↔
      BGeRead Q e o (BFsInside Q e o p) G v u := by
  have test := bge_points w hr ar br mask hp ph wide (bce_list trial inside) read ai je
    path ki hl le pv ly dy
  exact ⟨fun pick => test.mp (fun _ _ => bpo_member w (bv_forget w pick).2.1),
    fun rate => bce_restore trial (test.mpr rate)⟩

#print axioms bge_misses
#print axioms bge_points
#print axioms bge_pick
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
