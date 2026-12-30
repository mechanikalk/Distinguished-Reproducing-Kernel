import BXdReturn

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
variable {E₀ : X → Prop}

/-- A fresh mark changes the sum of the surviving positions exactly
    when it is a point. Earlier marks may include misses. -/
theorem bzk_change (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (list : BCeList Q e o r k F) (pair : BCeIn Q e o r x y) (fresh : BCuFresh Q F x y)
    (base : BARead Q e o A B p F a s)
    (after : BARead Q e o A B p (BVInsert Q F x y) b t) :
    ¬ SameRow Q t s ↔ BUPoint Q e o A B x y := by
  obtain ⟨m,pp,read⟩ := id base
  obtain ⟨i,hi,ni,_,cell⟩ := bce_seen w hp wide pp pair
  constructor
  · intro changed
    rcases bu_decide w (be_integer w ar) (be_integer w br) hp hi with hit|miss
    · exact (bce_hit w hr ar br hp wide pair cell).mp hit
    have unchanged : BARead Q e o A B p (BVInsert Q F x y) a s := by
      refine ⟨m,pp,bv_scan read ?_⟩
      intro j
      have cut := bv_cut (A:=A) (B:=B) (F:=F) w hp pp cell j
      exact ⟨fun old => cut.mp ⟨old,fun ji => miss (bu_hit_move w old.1 am_refl ji)⟩,
        fun next => (cut.mpr next).1⟩
    exact (changed (ba_single w after unchanged).2).elim
  intro point ts
  obtain ⟨_,u,_,next,other,_,uj⟩ := bsq_delete w hr ar br hp wide list pair point fresh base
  have us := am_trans (ba_single w next after).2 ts
  have grp := an_group w
  have blank := grp.cancel uj (grp.reversible.toProbeSum.zero (ra_origin w) u).2 (am_rev us)
  exact ni (am_trans (bv_cell_same w hp pp cell other) blank)

#print axioms bzk_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
