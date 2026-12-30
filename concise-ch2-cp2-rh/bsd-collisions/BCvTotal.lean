import BCvTwo
import BCvTest
import BCvBalance
import BCvCharge
import BCvRectangle
import BCvTally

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

/-- Partition all four readings by the same residue. The p abscissas
    and p ordinates are read in full. Both grids use the cubic value
    of their first coordinate, including all diagonal hits. -/
theorem bcv_total (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (sq : am_mul Q e o p p m)
    (affine : CountRead Q e o (BUHit Q e o A B p) m c k)
    (pairs : CountRead Q e o (BCvHit Q e o A p) m d l) :
    BCvBalance Q e o u v p p c d p := by
  have hu := rc_succ (count_one w) two
  have hv := rc_succ hu three
  have values := bcv_value w hp hA hB
  have roots := bcv_root w hp
  obtain ⟨_,full⟩ := bcv_full w hp.1
  refine bcv_tally (J:=BCvBalance Q e o u v) w hp.1
    (bcv_steps w values) (bcv_steps w roots)
    (bcv_labels w hp sq values) (bcv_labels w hp sq values)
    (bcv_balance_zero w hu hv) (bcv_balance_add w hu hv) ?_ full full affine pairs
  intro t ht tp V W Y Z fv fw fy fz a b c d i j k q left right grid charges
  have xs := bcv_row w values ht tp fv
  have ys := bcv_row w roots ht tp fw
  have mult := bcv_rectangle w hp sq xs ys
    (bcv_affine w hA hB hp sq ht tp fy) left right grid
  have ha := (count_read_counts w left).2.1
  have hb := (count_read_counts w right).2.1
  have hc := (count_read_counts w grid).2.1
  have hd := (count_read_counts w charges).2.1
  obtain ⟨x,_,va⟩ := cd_mul w hv ha
  obtain ⟨y,dv⟩ := (an_group w).reversible.toProbeSum.total d v
  exact bcv_balance w ha hb hc hd hu hv mult (bcv_two w hp (.inl ht) ys right two) va dv
    (bcv_charge w hp hA hB sq xs (bcv_table w hp ht tp fz) left charges two three va dv)

#print axioms bcv_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
