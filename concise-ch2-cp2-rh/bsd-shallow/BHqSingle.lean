import BHqTest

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

/-- One unproved pair, with no old marks. -/
theorem bhq_single (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hx : ZRational Q e o x) (hy : ZRational Q e o y) :
    BVOutside Q e o (BHqAt Q e o A B i (BVInsert Q (fun _ _ => False) x y) (BOTotal Q e o G)) ↔
      BUPoint Q e o A B x y := by
  have oi : IntrinsicSum Q o i i := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  have test := bhq_fit w hA hB mask nh path (bcu_empty am_refl) oi hx hy
  exact ⟨fun yes => (test.mp yes).1,fun pt => test.mpr ⟨pt,fun _ _ bad _ _ => bad⟩⟩

/-- Keep one pair on its own and compare it to each earlier pair.
    At each comparison use the same prime and the same three total
    values. The second test asks for one more deletion. -/
def BHqNew (Q : X → X → Prop) (e o A B i : X) (T : X → X → Prop)
    (C : X → Prop) (x : X) : Prop :=
  ∃ y, ZRational Q e o x ∧ ZRational Q e o y ∧
    BVOutside Q e o (BHqAt Q e o A B i (BVInsert Q (fun _ _ => False) x y) T) ∧
    ∀ a b, C a → ZRational Q e o a → ZRational Q e o b →
      ∀ d, IntrinsicSum Q e d i →
        BVOutside Q e o (fun p =>
          BHqAt Q e o A B i (BVInsert Q (fun _ _ => False) a b) T p →
          BHqAt Q e o A B d (BVInsert Q (BVInsert Q (fun _ _ => False) a b) x y) T p)

/-- Even the comparison pair need not be assumed to lie on the curve. -/
theorem bhq_new (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (rows : ∀ a b, C a → SameRow Q a b → C b) :
    BHqNew Q e o A B i (BOTotal Q e o G) C x ↔ BULive Q e o A B x ∧ ¬ C x := by
  have oe : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  have oi : IntrinsicSum Q o i i := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  constructor
  · rintro ⟨y,hx,hy,yes,more⟩
    have pt := (bhq_single w hA hB mask nh path hx hy).mp yes
    refine ⟨⟨y,pt⟩,?_⟩
    intro cx
    obtain ⟨d,ed⟩ := (an_group w).reversible.onto e i
    have marks := bcu_insert (bcu_empty am_refl) oe pt (fun _ _ bad _ _ => bad)
    have both := bv_map (bv_join w yes (more x y cx hx hy d ed)) (fun _ _ r => r.2 r.1)
    have fresh := ((bhq_fit w hA hB mask nh path marks ed hx hy).mp both).2
    exact fresh x y (.inr ⟨am_refl,am_refl⟩) am_refl am_refl
  rintro ⟨⟨y,pt⟩,out⟩
  refine ⟨y,pt.1,pt.2.1,(bhq_single w hA hB mask nh path pt.1 pt.2.1).mpr pt,?_⟩
  intro a b ca ha hb d ed
  rcases bhq_point w hA hB ha hb with old|⟨no,_⟩
  · have marks := bcu_insert (bcu_empty am_refl) oe old (fun _ _ bad _ _ => bad)
    have fresh : BCuFresh Q (BVInsert Q (fun _ _ => False) a b) x y := by
      rintro u v (bad|⟨ua,_⟩) xu _
      · exact bad
      exact out (rows a x ca (am_rev (am_trans xu ua)))
    exact bv_map ((bhq_fit w hA hB mask nh path marks ed pt.1 pt.2.1).mpr ⟨pt,fresh⟩)
      (fun _ _ check _ => check)
  exact bv_map (bhq_test w hA hB mask nh (bcu_empty am_refl) ha hb)
    (fun _ _ check hit => (no ((check i G i path oi).mp hit).1).elim)

#print axioms bhq_single
#print axioms BHqNew
#print axioms bhq_new
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
