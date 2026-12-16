import SignedAxis

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- A compact isometry carries the other face exactly when its image
    of the affine origin lies on the leading scalar axis. -/
theorem hs_preserves_both (w : rw_marked Q e o f M D P) (law : hs_preserves Q e o true R)
    (et : R (e,o) T) : hs_preserves Q e o false R ↔ SameRow Q T.2 o := by
  have ee : hs_form Q e o true (e,o) (e,o) e := hs_from_origin w true o
  have tt := (law et et e).mp ee
  constructor
  · intro other
    exact (hs_axis_exact w tt).mp ((other et et e).mp (hs_from_origin w false o))
  intro zo A B U V au bv s
  refine (hs_companion w A B ee am_refl s).trans (Iff.trans ?_ (hs_companion w U V tt zo s).symm)
  constructor
  · rintro ⟨r,i,j,p,d,ab,ai,bj,ij,pp,rs⟩
    exact ⟨r,i,j,p,d,(law au bv r).mp ab,(law au et i).mp ai,(law et bv j).mp bj,ij,pp,rs⟩
  rintro ⟨r,i,j,p,d,ab,ai,bj,ij,pp,rs⟩
  exact ⟨r,i,j,p,d,(law au bv r).mpr ab,(law au et i).mpr ai,(law et bv j).mpr bj,ij,pp,rs⟩

/-- With the slots reversed the two factors through the unit exchange
    order. The recovered scalar commutation is essential here. -/
theorem hs_reverses_both (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o true R)
    (et : R (e,o) T) : hs_reversal Q e o false R ↔ SameRow Q T.2 o := by
  have ee : hs_form Q e o true (e,o) (e,o) e := hs_from_origin w true o
  have tt := (law et et e).mp ee
  constructor
  · intro other
    exact (hs_axis_exact w tt).mp ((other et et e).mp (hs_from_origin w false o))
  intro zo A B U V au bv s
  refine (hs_companion w A B ee am_refl s).trans (Iff.trans ?_ (hs_companion w V U tt zo s).symm)
  constructor
  · rintro ⟨r,i,j,p,d,ab,ai,bj,ij,pp,rs⟩
    exact ⟨r,j,i,p,d,(law au bv r).mp ab,(law et bv j).mp bj,(law au et i).mp ai,
      aq_comm w ij (hs_axis w bj),pp,rs⟩
  rintro ⟨r,i,j,p,d,ab,ai,bj,ij,pp,rs⟩
  exact ⟨r,j,i,p,d,(law au bv r).mpr ab,(law au et j).mpr bj,(law et bv i).mpr ai,
    aq_comm w ij (hs_axis w bj),pp,rs⟩

/-- A reversal for either sign conjugates the quarter-turn. Preserving
    either signed form on the same action would leave that reading fixed. -/
theorem hs_no_mixed (w : rw_marked Q e o f M D P) (other : Bool)
    (all : hs_defined Q e R) (rev : hs_reversal Q e o sign R) :
    ¬ hs_preserves Q e o other R := by
  intro keep
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,ie,_,_,_,_,ne,ij,_⟩ := an_quarter w en
  have ri := ad_axis w ie
  have rj := am_star_axis w (am_star_rev w ij)
  obtain ⟨U,eu⟩ := all (e,o) am_unit
  obtain ⟨V,iv⟩ := all (i,o) ri
  have scale : hs_smul Q e o i (e,o) (i,o) := ⟨ie,am_zero_right w ri⟩
  have ju := (hs_reversing_rigid w rev all).2.2.2 (e,o) (i,o) U V i j am_unit eu iv ij scale
  have ee : hs_form Q e o other (e,o) (e,o) e := hs_from_origin w other o
  have vi := (keep iv eu i).mp (hs_first w ee scale.1 scale.2 ie)
  have vj := hs_first w ((keep eu eu e).mp ee) ju.1 ju.2 (am_one_right w rj)
  exact ne (hs_unique w vi vj)

#print axioms hs_preserves_both
#print axioms hs_reverses_both
#print axioms hs_no_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
