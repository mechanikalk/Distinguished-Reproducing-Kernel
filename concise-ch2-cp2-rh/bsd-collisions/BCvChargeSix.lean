import BCvChargePair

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

/-- The cyclic and reverse cyclic orders occupy disjoint triples of
    cells. Removing the first three leaves all of the other three. -/
theorem bcv_charge_orders (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (sq : am_mul Q e o p p m) (table : BCvTable Q e o p m C R)
    (grid : CountRead Q e o C m c k) (two : IntrinsicSum Q e e u)
    (three : IntrinsicSum Q u e v) (six : IntrinsicSum Q v v n)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p) (zp : Smaller Q e o z p)
    (xy : ¬ SameRow Q x y) (xz : ¬ SameRow Q x z) (yz : ¬ SameRow Q y z)
    (a : R x y) (b : R y z) (d : R z x) (g : R x z) (h : R y x) (l : R z y) :
    Within Q e o n c := by
  obtain ⟨i,ci,hi⟩ := bcv_charge_cell w hp sq table hx hy xp yp a
  obtain ⟨j,cj,hj⟩ := bcv_charge_cell w hp sq table hy hz yp zp b
  obtain ⟨r,cr,hr⟩ := bcv_charge_cell w hp sq table hz hx zp xp d
  obtain ⟨s,cs,hs⟩ := bcv_charge_cell w hp sq table hx hz xp zp g
  obtain ⟨q,cq,hq⟩ := bcv_charge_cell w hp sq table hy hx yp xp h
  obtain ⟨t,ct,ht⟩ := bcv_charge_cell w hp sq table hz hy zp yp l
  obtain ⟨_,_,_,first,rest,sum⟩ := bcv_charge_three w grid two three hi hj hr
    (fun eq => xy (bq_cell_unique w hp.1 ci cj eq).1)
    (fun eq => xz (bq_cell_unique w hp.1 ci cr eq).1)
    (fun eq => yz (bq_cell_unique w hp.1 cj cr eq).1)
  have retain {z : X}
      (hit : rc_count Q e o z ∧ ¬ SameRow Q z o ∧ Within Q e o z m ∧
        ∀ f, SameRow Q z f → C f)
      (iz : ¬ SameRow Q i z) (jz : ¬ SameRow Q j z) (rz : ¬ SameRow Q r z) :
      rc_count Q e o z ∧ ¬ SameRow Q z o ∧ Within Q e o z m ∧ ∀ f, SameRow Q z f →
        ((C f ∧ ¬ SameRow Q i f) ∧ ¬ SameRow Q j f) ∧ ¬ SameRow Q r f :=
    ⟨hit.1,hit.2.1,hit.2.2.1,fun f zf =>
      ⟨⟨⟨hit.2.2.2 f zf,fun eq => iz (am_trans eq (am_rev zf))⟩,
         fun eq => jz (am_trans eq (am_rev zf))⟩,
       fun eq => rz (am_trans eq (am_rev zf))⟩⟩
  have keepS := retain hs
    (fun eq => yz (bq_cell_unique w hp.1 ci cs eq).2)
    (fun eq => xy (am_rev (bq_cell_unique w hp.1 cj cs eq).1))
    (fun eq => xz (am_rev (bq_cell_unique w hp.1 cr cs eq).1))
  have keepQ := retain hq
    (fun eq => xy (bq_cell_unique w hp.1 ci cq eq).1)
    (fun eq => xz (am_rev (bq_cell_unique w hp.1 cj cq eq).2))
    (fun eq => yz (am_rev (bq_cell_unique w hp.1 cr cq eq).1))
  have keepT := retain ht
    (fun eq => xz (bq_cell_unique w hp.1 ci ct eq).1)
    (fun eq => yz (bq_cell_unique w hp.1 cj ct eq).1)
    (fun eq => xy (bq_cell_unique w hp.1 cr ct eq).2)
  obtain ⟨_,d',_,second,last,sub⟩ := bcv_charge_three w rest two three keepS keepQ keepT
    (fun eq => xy (bq_cell_unique w hp.1 cs cq eq).1)
    (fun eq => xz (bq_cell_unique w hp.1 cs ct eq).1)
    (fun eq => yz (bq_cell_unique w hp.1 cq ct eq).1)
  exact bds_harmonic_add w first
    (within_trans w second ⟨d',(count_read_counts w last).2.1,sub⟩) six sum

#print axioms bcv_charge_orders
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
