import AbcParcelList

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

variable {H J N : X}

/-- Forget the power comparisons after using both ends of the
    label interval. They force s < c ≤ s² and j < s. -/
theorem abc_parcel_entry (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (kl : IntrinsicSum Q k e l)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s u)
    (hit : AbcSmoothEntry Q e o s k l a b j) :
    AbcParcelSum Q e o s s u a b ∧ rc_count Q e o j ∧
      (¬ SameRow Q j o) ∧ Smaller Q e o j s := by
  obtain ⟨sa,sb,cop,hj,nj,c,x,y,z,t,sum,sc,ck,sk,sl,jy,tx,xz⟩ := hit
  obtain ⟨g,hg,_,sg⟩ := abc_smooth_strict w hs sc.1 hj nj ck sk jy tx
  obtain ⟨js,cu⟩ := abc_smooth_strip_bound w hk nk kl hs ns
    sc.1 sc.2.1 hj ck sk sl jy tx xz ss
  exact ⟨⟨sa,sb,cop,c,sum,sc,⟨g,hg,sg⟩,cu⟩,hj,nj,js⟩

/-- At one support, one table suffices for every exponent.
    The full count and the restricted linear count share its width. -/
theorem abc_parcel_entries (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s u)
    (hH : rc_count Q e o H) (Hs : am_mul Q e o H s N)
    (table : AbcParcelTable Q e o s s u H) :
    ∀ k l, rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
      AbcAtMost Q e o N (AbcSmoothEntry Q e o s k l) ∧
      AbcAtMost Q e o s (fun a b j => AbcSmoothEntry Q e o s k l a b j ∧
        ∃ v, am_mul Q e o H j v ∧ Within Q e o v s) := by
  intro k l hk nk kl
  constructor
  · refine abc_parcel_list w hH (count_mul w hH hs Hs) table ?_
    intro a b j hit
    obtain ⟨ab,hj,nj,g,hg,_,jg⟩ := abc_parcel_entry w hk nk kl hs ns ss hit
    obtain ⟨v,_,Hj⟩ := cd_mul w hH hj
    exact ⟨ab,hj,nj,v,Hj,abc_mul_mono w hH hs (abc_within_self w H) ⟨g,hg,jg⟩ Hj Hs⟩
  refine abc_parcel_list w hH hs table ?_
  rintro a b j ⟨hit,limit⟩
  obtain ⟨ab,hj,nj,_⟩ := abc_parcel_entry w hk nk kl hs ns ss hit
  exact ⟨ab,hj,nj,limit⟩

#print axioms abc_parcel_entry
#print axioms abc_parcel_entries
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
