import BCeSplit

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

/-- Write c for all hits and l for the hits among k marks.
    If a are left and b marks miss, then (a+v)+k=(p+i)+b. -/
theorem bce_balance (w : rw_marked Q e o f M D P)
    (la : IntrinsicSum Q l a c) (lb : IntrinsicSum Q l b k)
    (ce : IntrinsicSum Q c e N) (nv : IntrinsicSum Q N v s)
    (ep : IntrinsicSum Q e p u) (ui : IntrinsicSum Q u i s)
    (av : IntrinsicSum Q a v z) (pi : IntrinsicSum Q p i t) :
    ∀ x, IntrinsicSum Q z k x ↔ IntrinsicSum Q t b x := by
  obtain ⟨g,cv⟩ := (an_group w).reversible.toProbeSum.total c v
  have ge := bp_swap w ce nv cv
  have te := bp_swap w (an_swap w ep) ui pi
  have gt := (an_group w).cancel (an_swap w ge) (an_swap w te) am_refl
  have zl := (ag_rows w am_refl am_refl gt).mp (bp_swap w (an_swap w la) cv av)
  exact fun _ => ⟨defect_assoc w zl lb,az_rotate w zl lb⟩

/-- The input is just the three entries of T at the prime and the
    remaining affine tally. No point or hit test on the candidates. -/
def BCeFit (Q : X → X → Prop) (e o A B p i k : X) (F T : X → X → Prop) : Prop :=
  ∃ a s v z t, BARead Q e o A B p F a s ∧ BGdJump Q e o T p v ∧
    IntrinsicSum Q a v z ∧ IntrinsicSum Q p i t ∧ IntrinsicSum Q z k t

theorem bce_read (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h) (wide : BCeWide Q e o r p)
    (list : BCeList Q e o r k F) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (read : BARead Q e o A B p F a y) (jump : BGdJump Q e o (BOTotal Q e o G) p v)
    (av : IntrinsicSum Q a v z) (pi : IntrinsicSum Q p i t) :
    ∃ m b l, am_mul Q e o p p m ∧ CountRead Q e o (BCeMiss Q e o A B p F) m b l ∧
      (∀ x, IntrinsicSum Q z k x ↔ IntrinsicSum Q t b x) ∧
      (SameRow Q b o ↔ ∀ x y, F x y → BUPoint Q e o A B x y) := by
  have hA := be_integer w ar
  have hB := be_integer w br
  have law := bu_reading w hA hB mask
  have layer := law.2.2.2 i G path
  obtain ⟨N,grid,_⟩ := (law.2.1 p hp).1
  obtain ⟨m,c,u,pp,all,ce⟩ := id grid
  obtain ⟨l,d,_,b,j,rest,miss,ld,lb⟩ := bce_split w hA hB hp hr wide list pp all
  have la := (ag_rows w am_refl (ba_single w rest read).1 am_refl).mp ld
  obtain ⟨q,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  obtain ⟨s,qi⟩ := (an_group w).reversible.toProbeSum.total q i
  obtain ⟨g,pg⟩ := layer.1.1 p hp.1 hp.2.1
  have gv := (bgd_jump w layer.1 hp pg).mp jump
  have nv := (ag_rows w am_refl gv am_refl).mp
    (layer.2.2.1 p N q s g hp ph grid ep qi pg)
  exact ⟨m,b,j,pp,miss,bce_balance w la lb ce nv ep qi av pi,
    bce_zero w hr ar br hp wide pp list miss⟩

#print axioms bce_balance
#print axioms BCeFit
#print axioms bce_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
