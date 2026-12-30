import AbcSlopeBox

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {W Y H L : X}

/-- A relation may provide more than one index for an entry. All
    entries at indices agreeing by rows must agree in every coordinate. -/
theorem abc_slope_list (w : rw_marked Q e o f M D P)
    {S : X → X → X → Prop} {R : X → X → X → X → Prop}
    (hW : rc_count Q e o W)
    (all : ∀ a b c, S a b c → ∃ l, rc_count Q e o l ∧ Smaller Q e o l W ∧ R a b c l)
    (sep : ∀ a b c i j k l t, S a b c → S i j k → rc_count Q e o l →
      R a b c l → R i j k t → SameRow Q l t →
      SameRow Q a i ∧ SameRow Q b j ∧ SameRow Q c k) :
    AbcAtMost Q e o W S := by
  intro n T hn cover inj
  refine abc_pigeon w (R := fun u l => ∃ a b c,
    T u a b c ∧ S a b c ∧ rc_count Q e o l ∧ R a b c l) hn hW ?_ ?_
  · intro u hu un
    obtain ⟨a,b,c,entry,hit⟩ := cover u hu un
    obtain ⟨l,hl,lW,slot⟩ := all a b c hit
    exact ⟨l,hl,lW,a,b,c,entry,hit,hl,slot⟩
  rintro u v l t ⟨a,b,c,first,h1,hl,r1⟩ ⟨i,j,k,second,h2,_,r2⟩ same
  obtain ⟨ai,bj,ck⟩ := sep a b c i j k l t h1 h2 hl r1 r2 same
  exact inj u v a b c i j k first second ai bj ck

/-- The bound applies for every positive W with Y² ≤ Wxyz. -/
theorem abc_slope_box (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (xy : am_mul Q e o x y p) (pz : am_mul Q e o p z q)
    (hY : rc_count Q e o Y) (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (YY : am_mul Q e o Y Y L) (Wq : am_mul Q e o W q H) (LH : Within Q e o L H) :
    AbcAtMost Q e o W (AbcSlopeBox Q e o Y x y z) := by
  refine abc_slope_list w (R := fun a _ c l => AbcSlopeSlot Q e o W a c l) hW ?_ ?_
  · rintro a b c ⟨_,_,point,_⟩
    exact abc_slope_slot w point hW nW
  intro a b c i j k l t left right hl first second same
  exact abc_slope_decode w hx hy hz xy pz hY hW YY Wq LH left right hl first
    (abc_slope_slot_row w second (am_rev same))

#print axioms abc_slope_list
#print axioms abc_slope_box
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
