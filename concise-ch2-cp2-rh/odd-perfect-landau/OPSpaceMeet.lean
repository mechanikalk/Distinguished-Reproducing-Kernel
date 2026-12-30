import OPSpaceWidth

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

/-- A nonunit row meeting the residual of an even mark. -/
def OPSpaceMeet (Q : X → X → Prop) (e o d b p c : X) : Prop :=
  rc_count Q e o c ∧ (¬ SameRow Q c e) ∧
    ∃ q, OPNestRead Q e o d b p q ∧ CountDvd Q e o c q

theorem op_space_read (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (meet : OPSpaceMeet Q e o d b p c) (rd : OPNestRead Q e o d b p q) :
    CountDvd Q e o c q := by
  obtain ⟨_,_,i,ri,ci⟩ := meet
  exact cd_move w ci am_refl (op_nest_same w two am_refl ri rd)

/-- The gcd of the two residuals decides the existence of a shared row. -/
theorem op_space_test (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (pq : OPNestRead Q e o d b p q) (ri : OPNestRead Q e o d b r i) :
    (∃ c, OPSpaceMeet Q e o d b p c ∧ OPSpaceMeet Q e o d b r c) ∨
      ¬ ∃ c, OPSpaceMeet Q e o d b p c ∧ OPSpaceMeet Q e o d b r c := by
  obtain ⟨g,gcd⟩ := count_gcd w pq.2.1 ri.2.1
  rcases hs_row_cases w g e with ge|ne
  · right
    rintro ⟨c,pc,rc⟩
    have cg := count_greatest w gcd pc.1 (op_space_read w two pc pq) (op_space_read w two rc ri)
    obtain ⟨z,hz,cz⟩ := cd_move w cg am_refl ge
    exact pc.2.1 (factor_one w pc.1 hz cz).1
  exact .inl ⟨g,⟨gcd.1,ne,q,pq,gcd.2.1⟩,gcd.1,ne,i,ri,gcd.2.2.1⟩

/-- Any nonunit divisor at a mark on the covered stride
    exceeds the whole block width. -/
theorem op_space_big {F J : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hJ : rc_count Q e o J) (hf : rc_count Q e o F)
    (cover : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i J → CountDvd Q e o i F)
    (rd : OPNestRead Q e o d b p q) (hit : OPNestHit Q e o F k v p q)
    (meet : OPSpaceMeet Q e o d b p c) : rc_count Q e o c ∧ Smaller Q e o J c := by
  obtain ⟨hp,_,i,x,a,n,band,fi,xx,ae,pq⟩ := hit
  have cq := op_space_read w two meet rd
  have hx := count_mul w hf band.1 fi
  have cn := cd_trans w cq ⟨p,hp.1,aq_comm w pq (cd_axis w rd.2.1)⟩
  have nc : ¬ SameRow Q c o := by
    obtain ⟨_,_,cy⟩ := cn
    exact fun co => roc_live w (count_mul w hx hx xx) ae ((am_zero w cy).mpr (.inl co))
  exact ⟨meet.1,(op_bound w meet.1 hJ).resolve_left fun cj =>
    meet.2.1 ((op_column_omit w hx (show CountDvd Q e o F x from ⟨i,band.1,fi⟩) xx ae).1
      c meet.1 (cover c meet.1 nc cj) cn)⟩

#print axioms OPSpaceMeet
#print axioms op_space_read
#print axioms op_space_test
#print axioms op_space_big
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
