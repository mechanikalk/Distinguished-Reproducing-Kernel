import AbcOccurrenceLaws
import AbcOccurrenceRange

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

/-- All prime images containing x also contain s. No limit on
    repetitions enters this test, and s need not be squarefree. -/
def AbcSmooth (Q : X → X → Prop) (e o s x : X) : Prop :=
  rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
    ∀ p, CountPrime Q e o p → CountDvd Q e o p x → CountDvd Q e o p s

/-- Use the same relation on the whole collection. A row can have
    several codes, but an agreed code determines one row. -/
def AbcSmoothCodes (Q : X → X → Prop) (e o W : X) (S : X → Prop) : Prop :=
  ∃ R : X → X → Prop, (∀ x, S x → ∃ i, rc_count Q e o i ∧ Smaller Q e o i W ∧ R x i) ∧
    ∀ x y i j, R x i → R y j → SameRow Q i j → SameRow Q x y

variable {W u' v' t' : X}

theorem abc_smooth_pack (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (ub : Smaller Q e o u b)
    (hv : rc_count Q e o v) (vd : Smaller Q e o v d)
    (hd : rc_count Q e o d) (db : am_mul Q e o d b W)
    (du : am_mul Q e o d u t) (tv : IntrinsicSum Q t v i) :
    Smaller Q e o i W := by
  obtain ⟨j,_,⟨_,_,_,a,da,av⟩,g,hg,ng,jg⟩ := abc_append w hd hu hv ub vd db
  have ij := (an_group w).single tv
    ((ag_rows w (am_congr w da du am_refl am_refl) am_refl am_refl).mp av)
  exact ⟨g,hg,ng,(ag_rows w (am_rev ij) am_refl am_refl).mp jg⟩

theorem abc_smooth_unpack (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (vd : Smaller Q e o v d)
    (hu' : rc_count Q e o u') (hv' : rc_count Q e o v') (vd' : Smaller Q e o v' d)
    (du : am_mul Q e o d u t) (tv : IntrinsicSum Q t v i)
    (du' : am_mul Q e o d u' t') (tv' : IntrinsicSum Q t' v' j)
    (ij : SameRow Q i j) : SameRow Q u u' ∧ SameRow Q v v' := by
  have keep := vd
  obtain ⟨a,ha,_,va⟩ := keep
  exact abc_decode w (count_add w hv ha va) ⟨hu,hv,vd,t,du,tv⟩ ⟨hu',hv',vd',t',du',tv'⟩ ij

#print axioms AbcSmooth
#print axioms AbcSmoothCodes
#print axioms abc_smooth_pack
#print axioms abc_smooth_unpack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
