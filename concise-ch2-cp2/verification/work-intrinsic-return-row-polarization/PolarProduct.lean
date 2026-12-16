import TransportResults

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

/-- A pair represents a scalar by adding its first component to the
    product of the selected quarter turn with its second component. -/
def pz_coord (Q : X → X → Prop) (e o i a b x : X) :=
  ∃ v, am_mul Q e o i b v ∧ IntrinsicSum Q a v x

theorem pz_add (w : rw_marked Q e o f M D P) (ai : Aligned Q e i)
    (p₁ : pz_coord Q e o i a b x) (p₂ : pz_coord Q e o i c d y)
    (ac : IntrinsicSum Q a c u) (bd : IntrinsicSum Q b d v) :
    IntrinsicSum Q x y z ↔ pz_coord Q e o i u v z := by
  obtain ⟨h,ib,ah⟩ := p₁
  obtain ⟨j,id,cj⟩ := p₂
  constructor
  · intro xy
    obtain ⟨t,iv,_⟩ := am_total w ai v
    exact ⟨t,iv,raq_medial w ah cj ac (ag_distrib w bd ib id iv) xy⟩
  rintro ⟨t,iv,ut⟩
  exact raq_medial w ac (ag_distrib w bd ib id iv) ah cj ut

/-- The selected quarter turn forces the minus sign in the product.
    Neither the component arithmetic nor the result uses external scalars. -/
theorem pz_product (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (ax : Aligned Q e a) (bx : Aligned Q e b) (cx : Aligned Q e c) (dx : Aligned Q e d)
    (p₁ : pz_coord Q e o i a b x) (p₂ : pz_coord Q e o i c d y)
    (ac : am_mul Q e o a c p) (bd : am_mul Q e o b d q)
    (ad : am_mul Q e o a d r) (bc : am_mul Q e o b c s)
    (sub : IntrinsicSum Q u q p) (add : IntrinsicSum Q r s v) :
    am_mul Q e o x y z ↔ pz_coord Q e o i u v z := by
  have g := an_group w
  have ai := ad_axis w ii
  obtain ⟨h,ib,ah⟩ := p₁
  obtain ⟨j,id,cj⟩ := p₂
  obtain ⟨l,ir,_⟩ := am_total w ai r
  obtain ⟨m,is',_⟩ := am_total w ai s
  obtain ⟨t,iv,_⟩ := am_total w ai v
  have aj := raq_cross w id ad ir
  have hc := am_compose w ib bc is'
  have lm := ag_distrib w add ir is' iv
  obtain ⟨a',iq,_⟩ := am_total w ai q
  obtain ⟨k,ia',_⟩ := am_total w ai a'
  have hj := am_compose w ib (raq_cross w id bd iq) ia'
  have qk := (an_left w en).mp (am_compose w ii iq ia')
  obtain ⟨u',pk'⟩ := g.reversible.total p k
  have pk := (ag_rows w am_refl am_refl
    (g.assoc sub qk pk' (g.reversible.zero g.origin u).2)).mp pk'
  obtain ⟨z',yx,_⟩ := am_total w (an_sum_axis w cx (am_closed w id dx) cj) x
  have xy := ah_reverse w (an_sum_axis w ax (am_closed w ib bx) ah) yx
  obtain ⟨b',pt⟩ := g.reversible.total p t
  have bk := az_expand w ah cj xy ac aj hc hj lm pt
  have ut := raq_medial w pt (g.reversible.zero g.origin k).2 pk (g.reversible.zero g.origin t).2 bk
  constructor
  · intro hxy
    exact ⟨t,iv,(ag_rows w am_refl am_refl (am_congr w xy hxy am_refl am_refl)).mp ut⟩
  rintro ⟨t',iv',ut'⟩
  have tt := am_congr w iv iv' am_refl am_refl
  exact am_move w xy am_refl am_refl (g.single ut ((ag_rows w am_refl tt am_refl).mpr ut'))

#print axioms pz_coord
#print axioms pz_add
#print axioms pz_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
