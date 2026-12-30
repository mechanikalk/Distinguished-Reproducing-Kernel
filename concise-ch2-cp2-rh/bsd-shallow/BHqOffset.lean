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

/-- With the same marks and table there is at most one offset,
    even at an exceptional prime. -/
theorem bhq_unique (w : rw_marked Q e o f M D P)
    (src : BOData Q e o G) (hp : CountPrime Q e o p)
    (left : BHqAt Q e o A B d F (BOTotal Q e o G) p)
    (right : BHqAt Q e o A B r F (BOTotal Q e o G) p) : SameRow Q d r := by
  obtain ⟨u,a,x,read,first,pd,ua⟩ := left
  obtain ⟨v,b,y,other,second,pr,vb⟩ := right
  obtain ⟨l,pl⟩ := src.1 p hp.1 hp.2.1
  have ab := am_trans (am_rev ((bgd_jump w src hp pl).mp first))
    ((bgd_jump w src hp pl).mp second)
  have xy := (an_group w).single ((ag_rows w (bv_single w read other) ab am_refl).mp ua) vb
  exact (an_group w).cancel pd pr xy

/-- If the pair is already marked or off the curve, the offset
    is one larger. The exclusion is independent of the depth. -/
theorem bhq_skip (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (marks : BCuList Q e o A B s F)
    (hx : ZRational Q e o x) (hy : ZRational Q e o y)
    (no : ¬ (BUPoint Q e o A B x y ∧ BCuFresh Q F x y)) :
    BVOutside Q e o (fun p => ∀ i G d r, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      IntrinsicSum Q s d i → IntrinsicSum Q d e r →
        BHqAt Q e o A B r (BVInsert Q F x y) (BOTotal Q e o G) p) := by
  have same : BVOutside Q e o (fun p => ∀ N, BVTally Q e o A B p F N →
      BVTally Q e o A B p (BVInsert Q F x y) N) := by
    rcases bsg_cases (x:=x) (y:=y) w marks with hit|fresh
    · exact bv_all w (fun _ _ _ => (bsg_same_tally w marks hit).mpr)
    have out := ((bhq_point w hA hB hx hy).resolve_left (fun pt => no ⟨pt,fresh⟩)).2
    exact bv_map out (fun _ _ all N => (all F N).mpr)
  obtain ⟨j,ej⟩ := (an_group w).reversible.onto e s
  have before := bhq_list w hA hB mask nh marks (an_swap w ej)
  refine bv_map (bv_join w before same) ?_
  rintro p _ ⟨prior,also⟩ i G d r path sd dr
  have jr := az_rotate w (an_swap w ej) (an_swap w dr) sd
  obtain ⟨a,v,u,read,jump,pr,av⟩ := (prior i G r path jr).mpr am_refl
  exact ⟨a,v,u,also a read,jump,pr,av⟩

/-- The full response, including existence. Once the pair and old
    marks are fixed, one exclusion works for every layer, every path
    to it and every proposed offset. -/
theorem bhq_offset (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (marks : BCuList Q e o A B s F)
    (hx : ZRational Q e o x) (hy : ZRational Q e o y) :
    BVOutside Q e o (fun p => ∀ i G d r, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      IntrinsicSum Q s d i → IntrinsicSum Q d e r → ∀ u,
        (BHqAt Q e o A B u (BVInsert Q F x y) (BOTotal Q e o G) p ↔
          ((BUPoint Q e o A B x y ∧ BCuFresh Q F x y) ∧ SameRow Q d u) ∨
          (¬ (BUPoint Q e o A B x y ∧ BCuFresh Q F x y) ∧ SameRow Q r u))) := by
  have src := (bu_reading w hA hB mask).1
  have cases : (BUPoint Q e o A B x y ∧ BCuFresh Q F x y) ∨
      ¬ (BUPoint Q e o A B x y ∧ BCuFresh Q F x y) := by
    rcases bsg_cases (x:=x) (y:=y) w marks with hit|fresh
    · exact .inr (fun yes => yes.2 x y hit am_refl am_refl)
    rcases bhq_point w hA hB hx hy with pt|bad
    · exact .inl ⟨pt,fresh⟩
    exact .inr (fun yes => bad.1 yes.1)
  have move : ∀ p G a b, BHqAt Q e o A B a (BVInsert Q F x y) G p → SameRow Q a b →
      BHqAt Q e o A B b (BVInsert Q F x y) G p := by
    rintro _ _ _ _ ⟨l,v,k,tally,jump,pa,lv⟩ ab
    exact ⟨l,v,k,tally,jump,(ag_rows w am_refl ab am_refl).mp pa,lv⟩
  rcases cases with yes|no
  · refine bv_map (bhq_test w hA hB mask nh marks hx hy) ?_
    intro p hp check i G d r path sd _ u
    have first := (check i G d path sd).mpr yes
    exact ⟨fun hit => .inl ⟨yes,bhq_unique w (bo_layer w src path).2 hp first hit⟩,
      fun pair => move p _ d u first (pair.resolve_right (fun bad => bad.1 yes)).2⟩
  refine bv_map (bhq_skip w hA hB mask nh marks hx hy no) ?_
  intro p hp check i G d r path sd dr u
  have last := check i G d r path sd dr
  exact ⟨fun hit => .inr ⟨no,bhq_unique w (bo_layer w src path).2 hp last hit⟩,
    fun pair => move p _ r u last (pair.resolve_left (fun bad => no bad.1)).2⟩

#print axioms bhq_unique
#print axioms bhq_skip
#print axioms bhq_offset
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
