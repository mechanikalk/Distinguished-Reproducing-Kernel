import PolarProduct
import TransportNames

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput

/-- An ordered pair of real rows represents exactly one complex row. -/
theorem pz_encode (w : rw_marked Q e o f M D P) (ai : Aligned Q e i)
    (sa : realRow Q e a) (sb : realRow Q e b) :
    ∃ x, complexRow Q e x ∧ pz_coord Q e o i a b x := by
  obtain ⟨t,ib,_⟩ := am_total w ai b
  obtain ⟨x,ax,at',_⟩ := ah_sum w (rw_line.mp sa.1) (am_closed w ib (rw_line.mp sb.1))
  exact ⟨x,rw_line.mpr ax,t,ib,at'⟩

theorem pz_decode (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ii : am_mul Q e o i i n) (ax : complexRow Q e x) :
    ∃ a b, realRow Q e a ∧ realRow Q e b ∧ pz_coord Q e o i a b x := by
  obtain ⟨a,b,t,sa,sb,ib,ab,_⟩ := ri_parts w en ii (rw_line.mp ax)
  exact ⟨a,b,(tn_real w am_refl).mpr sa,(tn_real w am_refl).mpr sb,t,ib,ab⟩

theorem pz_pair_eq (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ii : am_mul Q e o i i n)
    (sa : realRow Q e a) (sb : realRow Q e b) (sc : realRow Q e c) (sd : realRow Q e d)
    (h : pz_coord Q e o i a b x) (k : pz_coord Q e o i c d y) :
    SameRow Q x y ↔ SameRow Q a c ∧ SameRow Q b d := by
  obtain ⟨u,ib,au⟩ := h
  obtain ⟨v,id,cv⟩ := k
  have real {z : X} : realRow Q e z → am_star Q e o z z := (tn_real w am_refl).mp
  constructor
  · intro xy
    obtain ⟨_,_,s,_⟩ := am_star_total w
      (an_sum_axis w (rw_line.mp sc.1) (am_closed w id (rw_line.mp sd.1)) cv)
    exact ri_pin w en ii
      (ri_recover w en ii s (real sa) (real sb) ib ((ag_rows w am_refl am_refl xy).mp au))
      (ri_recover w en ii s (real sc) (real sd) id cv)
  rintro ⟨ac,bd⟩
  exact (an_group w).single ((ag_rows w ac (am_congr w ib id am_refl bd) am_refl).mp au) cv

/-- Read any candidate result in the coordinates already assigned to z. -/
theorem pz_read (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ii : am_mul Q e o i i n)
    (sa : realRow Q e a) (sb : realRow Q e b) (sc : realRow Q e c) (sd : realRow Q e d)
    (k : pz_coord Q e o i c d z) :
    pz_coord Q e o i a b z ↔ SameRow Q a c ∧ SameRow Q b d := by
  refine ⟨fun h => (pz_pair_eq w en ii sa sb sc sd h k).mp am_refl,?_⟩
  rintro ⟨ac,bd⟩
  obtain ⟨t,id,ct⟩ := k
  exact ⟨t,am_move w id am_refl (am_rev bd) am_refl,(ag_rows w ac am_refl am_refl).mpr ct⟩

/-- The involution is reflection of the second coordinate. -/
theorem pz_reflect (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ii : am_mul Q e o i i n) (sa : realRow Q e a) (sb : realRow Q e b)
    (h : pz_coord Q e o i a b x) (bd : IntrinsicSum Q b d o) :
    am_star Q e o x y ↔ pz_coord Q e o i a d y := by
  have g := an_group w
  obtain ⟨u,ib,au⟩ := h
  obtain ⟨v,id,_⟩ := am_total w (ad_axis w ii) d
  have uv := ag_distrib w bd ib id (am_zero_right w (ad_axis w ii))
  obtain ⟨j,_,xj,_⟩ := am_star_total w
    (an_sum_axis w (rw_line.mp sa.1) (am_closed w ib (rw_line.mp sb.1)) au)
  have ju := ri_reflect w en ii xj ((tn_real w am_refl).mp sa) ((tn_real w am_refl).mp sb) ib au
  obtain ⟨l,av⟩ := g.reversible.total a v
  have lj := g.assoc ju uv av (g.reversible.zero g.origin j).2
  have aj := (ag_rows w am_refl am_refl lj).mp av
  constructor
  · intro xy
    exact ⟨v,id,(ag_rows w am_refl am_refl (am_star_congr w xj xy am_refl)).mp aj⟩
  rintro ⟨t,it,ay⟩
  have jy := g.single ((ag_rows w am_refl (am_congr w id it am_refl am_refl) am_refl).mp aj) ay
  exact am_star_move w xj am_refl jy

#print axioms pz_encode
#print axioms pz_decode
#print axioms pz_pair_eq
#print axioms pz_read
#print axioms pz_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
