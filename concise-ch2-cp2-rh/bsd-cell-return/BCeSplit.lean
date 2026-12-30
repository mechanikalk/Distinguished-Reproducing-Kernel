import BCeMarks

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

/-- The rejected members of the proposed list, read on the same grid. -/
def BCeMiss (Q : X → X → Prop) (e o A B p : X) (F : X → X → Prop) (t : X) : Prop :=
  BVMarked Q e o p F t ∧ ¬ BUHit Q e o A B p t

/-- Splitting the grid by the marks and splitting the marks by the
    grid give the same intersection. Keep the two complementary counts. -/
theorem bce_split (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (hr : rc_count Q e o r) (wide : BCeWide Q e o r p) (list : BCeList Q e o r i F)
    (pp : am_mul Q e o p p m) (grid : CountRead Q e o (BUHit Q e o A B p) m c u) :
    ∃ l a s b v, BARead Q e o A B p F a s ∧ CountRead Q e o (BCeMiss Q e o A B p F) m b v ∧
      IntrinsicSum Q l a c ∧ IntrinsicSum Q l b i := by
  obtain ⟨k,marks,test⟩ := bce_marks w hr hp wide pp list
  obtain ⟨l,a,_,s,both,rest,la,_⟩ := bqt_split (C:=BVMarked Q e o p F) w grid
    (fun t _ => test t)
  obtain ⟨j,b,_,v,also,miss,jb,_⟩ := bqt_split (C:=BUHit Q e o A B p) w marks
    (fun _ seen => bu_decide w hA hB hp seen.1)
  have same := count_read_unique w
    (T:=fun t => BUHit Q e o A B p t ∧ BVMarked Q e o p F t)
    (U:=fun t => BVMarked Q e o p F t ∧ BUHit Q e o A B p t)
    (fun _ _ _ _ xy => ⟨fun hit =>
      ⟨bce_mark_move w hit.2 xy,bu_hit_move w hit.1 am_refl xy⟩,
      fun hit => ⟨bu_hit_move w hit.2 am_refl (am_rev xy),bce_mark_move w hit.1 (am_rev xy)⟩⟩)
    both also am_refl
  exact ⟨l,a,s,b,v,⟨m,pp,rest⟩,miss,la,(ag_rows w same.1 am_refl am_refl).mpr jb⟩

theorem bce_zero (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (pp : am_mul Q e o p p m) (list : BCeList Q e o r i F)
    (miss : CountRead Q e o (BCeMiss Q e o A B p F) m b v) :
    SameRow Q b o ↔ ∀ x y, F x y → BUPoint Q e o A B x y := by
  constructor
  · intro bo x y xy
    have pair := bce_member w list xy
    obtain ⟨t,ht,nt,tm,cell⟩ := bce_seen w hp wide pp pair
    refine (bce_hit w hr ar br hp wide pair cell).mp ?_
    refine (bu_decide w (be_integer w ar) (be_integer w br) hp ht).resolve_right ?_
    intro no
    have seen : BQSeen Q e o (BCeMiss Q e o A B p F) m t := ⟨ht,nt,tm,⟨x,y,xy,cell⟩,no⟩
    obtain ⟨c,_,rest,ce⟩ := bt_take w miss (fun _ _ hit ij =>
      ⟨bce_mark_move w hit.1 ij,fun yes => hit.2 (bu_hit_move w yes am_refl (am_rev ij))⟩) seen
    exact roc_live w (count_read_counts w rest).2.1 ce bo
  intro good
  refine bqp_empty w miss ?_
  rintro _ ⟨_,_,_,⟨x,y,xy,cell⟩,no⟩
  exact no (bv_hit w (be_integer w ar) (be_integer w br) hp (good x y xy) cell)

#print axioms BCeMiss
#print axioms bce_split
#print axioms bce_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
