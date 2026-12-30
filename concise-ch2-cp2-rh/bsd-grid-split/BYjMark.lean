import BYjWeight
import BVCell
import BXCount

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p q t h x y : X}

/-- The actual position of a fixed pair at every retained prime.
    At skipped inputs the row is blank. -/
def BYjMark (Q : X → X → Prop) (e o h x y : X) : X → X → Prop :=
  BFsKeep Q o (BPgPrime Q e o h) (fun p t => BVCell Q e o p x y t)

/-- Transport the modulus without changing either coordinate or the position. -/
theorem byj_modulus (w : rw_marked Q e o f M D P)
    (pq : SameRow Q p q) (cell : BVCell Q e o p x y t) : BVCell Q e o q x y t := by
  have carry : ∀ u a, BVAt Q e o p u a → BVAt Q e o q u a := by
    rintro u a ⟨z,az,d,b,k,hd,pd,hb,dz,pb⟩
    exact ⟨z,az,d,b,k,hd,fun qd => pd (cd_move w qd (am_rev pq) am_refl),
      hb,dz,am_move w pb pq am_refl am_refl⟩
  obtain ⟨a,b,⟨l,le,div⟩,_,⟨r,hr,nr,br⟩,xa,yb⟩ := cell
  have other := bx_division_move w div pq
  exact ⟨a,b,⟨l,le,other⟩,other.2.2.1,⟨r,hr,nr,(ag_rows w am_refl am_refl pq).mp br⟩,
    carry x a xa,carry y b yb⟩

/-- The position bound comes from the grid itself. -/
theorem byj_mark_weight (w : rw_marked Q e o f M D P) :
    BYjWeight Q e o (BYjMark Q e o h x y) := by
  rintro p t hp np (⟨keep,a,b,⟨l,le,div⟩,ap,bp,_⟩|⟨_,to'⟩)
  · obtain ⟨m,_,pp⟩ := cd_mul w hp hp
    obtain ⟨k,hk,_,⟨q,hq,kq⟩,_,single⟩ :=
      (bq_grid w hp np pp).2 a b div.2.1 div.1 ap bp
    have kt := single t a b am_refl am_refl ⟨l,le,div⟩
    exact ⟨count_move w hk kt,.inl ⟨keep.1,m,pp,q,hq,(ag_rows w kt am_refl am_refl).mp kq⟩⟩
  exact ⟨rc_null to',.inr to'⟩

/-- Require a cell only where the prime is retained. -/
theorem byj_mark (w : rw_marked Q e o f M D P) (hh : rc_count Q e o h)
    (all : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → ∃ t, BVCell Q e o p x y t) :
    BOData Q e o (BYjMark Q e o h x y) ∧ BYjWeight Q e o (BYjMark Q e o h x y) := by
  have test := bpg_test w hh
  have weight := byj_mark_weight (h:=h) (x:=x) (y:=y) w
  refine ⟨⟨?_,fun p t hp np hit => .inl (weight p t hp np hit).1,?_⟩,weight⟩
  · intro p hp np
    rcases test.1 p hp np with keep|miss
    · obtain ⟨t,cell⟩ := all p keep.1 keep.2
      exact ⟨t,.inl ⟨keep,cell⟩⟩
    exact ⟨o,.inr ⟨miss,am_refl⟩⟩
  rintro p q a b hp np pq (⟨keep,cell⟩|⟨miss,ao⟩) (⟨yes,other⟩|⟨no,bo⟩)
  · obtain ⟨m,_,pp⟩ := cd_mul w hp hp
    exact bv_cell_same w keep.1 pp cell (byj_modulus w (am_rev pq) other)
  · exact (no ((test.2 p q hp np pq).mp keep)).elim
  · exact (miss ((test.2 p q hp np pq).mpr yes)).elim
  exact am_trans ao (am_rev bo)

#print axioms BYjMark
#print axioms byj_modulus
#print axioms byj_mark_weight
#print axioms byj_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
