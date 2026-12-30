import BXwBelow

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

/-- Only one positive charge is used in the reverse direction. The
    marked pairs are allowed to miss. No list or center is given. -/
def BXwOne (Q : X → X → Prop) (e o A B h d i : X) (G : X → X → Prop)
    (C : X → Prop) (x : X) : Prop :=
  ¬ C x ∧ ∀ y, BUSpan Q e o A B C x y → ¬ C y →
    ∃ p r V b, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BHwMax Q e o A B p r ∧
      (∀ z t, V z t → BCeGate Q e o d r z t ∧
        (BUPoint Q e o A B z t → BUSpan Q e o A B C y z ∧ ¬ C z ∧ ¬ BUSpan Q e o A B C z y)) ∧
      ¬ SameRow Q b o ∧ BXwRead Q e o A B p i b V G

theorem bxw_one (w : rw_marked Q e o f M D P)
    (mask : BUMask Q e o A B h) (two : IntrinsicSum Q e e d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (room : BXwRoom Q e o A B h d C x) : BXwOne Q e o A B h d i G C x := by
  refine ⟨room.1,?_⟩
  intro y xy cy
  obtain ⟨_,_,_,outside⟩ := room.2 y xy cy e (count_one w)
  obtain ⟨p,_,hp,_,ph,r,_,top,_,_,_,all⟩ := bv_witness w (outside o (rc_null am_refl))
  have empty : BCuList Q e o A B o (fun _ _ => False) := bcu_empty am_refl
  have start := bxw_read w top.1 top.2.1.1 top.2.1.2.1 mask hp ph top.2.1.2.2
    empty (fun _ _ bad => bad.elim) path
  have one : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  obtain ⟨b,V,bd,_,⟨_,gate,read⟩,_⟩ :=
    all i G path o (fun _ _ => False) (fun _ _ bad => bad.elim) start d e d two one
      (am_one_right w (cd_axis w (rc_succ (count_one w) two)))
  have eb := rc_injective w two bd am_refl
  refine ⟨p,r,V,b,hp,ph,top,?_,fun bo => am_one_live w (am_trans eb bo),read i G path⟩
  intro z t hit
  obtain ⟨mark,ok⟩ := gate z t hit
  exact ⟨mark,fun pt => (ok pt).resolve_left (fun ⟨_,_,bad,_⟩ => bad)⟩

/-- Extract a strict drop from a hit, using the jump of the specified
    layer. A marked miss cannot witness the positive charge. -/
theorem bxw_drop (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (one : BXwOne Q e o A B h d i G C x) : BUFree Q e o A B C x := by
  refine ⟨one.1,?_⟩
  intro y xy cy
  obtain ⟨p,r,V,b,hp,ph,⟨hr,⟨ar,br,wide⟩,_⟩,ok,nb,obs⟩ := one.2 y xy cy
  obtain ⟨_,_,_,read⟩ := bxw_tally w hA hB mask hp ph path obs
  obtain ⟨_,_,_,_,hit,z,t,zt,cell⟩ := (bt_pick w read).resolve_left nb
  obtain ⟨gate,drop⟩ := ok z t zt
  exact ⟨z,drop ((bce_hit w hr ar br hp wide gate.1 cell).mp hit)⟩

#print axioms BXwOne
#print axioms bxw_one
#print axioms bxw_drop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
