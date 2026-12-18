import RHBasisEntry
import RHBasisSum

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- Subtract a multiple of the last column, before restricting
    the residual to the lower rows. -/
def BasisRemainder (Q : X → X → Prop) (e o : X) (C : X → X → Prop) (n a j t : X) :=
  ∃ y d b, C j y ∧ BasisEntry Q e o n j d ∧ am_mul Q e o a d b ∧ IntrinsicSum Q b t y

theorem basis_remainder (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (indices : ∀ j, I j → rc_count Q e o j)
    (vec : BasisVector Q e o I C) (ra : ZRational Q e o a) :
    BasisVector Q e o I (BasisRemainder Q e o C n a) := by
  intro j hj
  obtain ⟨⟨y,cy⟩,ry,sy⟩ := vec j hj
  obtain ⟨d,entry⟩ := basis_entry_total w pin hn (indices j hj)
  obtain ⟨b,ad,_⟩ := am_total w (zr_axis w ra) d
  obtain ⟨t,bt⟩ := (an_group w).reversible.onto b y
  have rat : ∀ s, BasisRemainder Q e o C n a j s → ZRational Q e o s := by
    rintro s ⟨x,u,_,cx,col,au,eq⟩
    exact zr_sub w (ry x cx) (zr_mul w ra (basis_entry_rational w hn col) au) eq
  refine ⟨⟨t,y,d,b,cy,entry,ad,bt⟩,rat,?_⟩
  intro p q hp hq
  apply pin (rw_exact pin (zr_axis w (rat q hq)))
  obtain ⟨x,u,v,cx,cu,au,vp⟩ := hp
  obtain ⟨z,r,s,cz,cr,ar,sq⟩ := hq
  have ur := basis_entry_unique w pin hn cu cr
  have xz := sy x z cx cz
  subst r
  subst z
  have vs := am_congr w au ar am_refl am_refl
  exact (an_group w).cancel ((ag_rows w vs am_refl am_refl).mp vp) sq am_refl

theorem basis_lower_zero (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (sum : IndexSum Q o I H)
    (lower : ∀ i, I i → rc_count Q e o i ∧ ¬ Within Q e o n i)
    (vec : BasisVector Q e o I A) : BasisRead Q e o H A n o := by
  refine index_map sum (index_zero w sum) ?_
  intro i t hi eq
  subst t
  obtain ⟨a,ha⟩ := (vec i hi).1
  obtain ⟨b,hb⟩ := basis_entry_total w pin (lower i hi).1 hn
  have bo := basis_above w pin (lower i hi).1 (lower i hi).2 hb
  exact ⟨a,b,ha,hb,am_move w (am_zero_right w (zr_axis w ((vec i hi).2.1 a ha)))
    am_refl (am_rev bo) am_refl⟩

theorem basis_read_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (indices : ∀ i, I i → rc_count Q e o i)
    (vec : BasisVector Q e o I A)
    (x : BasisRead Q e o H A j a) (y : BasisRead Q e o H A j b) : SameRow Q a b := by
  refine index_single w sum ?_ x y
  rintro i _ _ hi ⟨p,r,ap,ir,pr⟩ ⟨q,s,aq,is',qs⟩
  have pq := (vec i hi).2.2 p q ap aq
  have rs := basis_entry_unique w pin (indices i hi) ir is'
  subst q
  subst s
  exact am_congr w pr qs am_refl am_refl

#print axioms BasisRemainder
#print axioms basis_remainder
#print axioms basis_lower_zero
#print axioms basis_read_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
