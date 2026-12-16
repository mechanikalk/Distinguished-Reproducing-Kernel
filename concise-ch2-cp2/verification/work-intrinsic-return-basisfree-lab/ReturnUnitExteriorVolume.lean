import ReturnUnitExteriorBasis

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

open HistoricalGram

namespace UnitExterior
variable {s : mg_side Q e f} {q r : X} {A B C F U V W : X × X × X}
variable {L M N R S T H J P : X × X}


/-- Ordinary minors for volume, independent of the chosen root. -/
def plain_wedge (Q : X → X → Prop) (e f : X) (A B U : X × X × X) :=
  minor Q e f (A.2.1,B.2.1) (A.2.2,B.2.2) U.1 ∧
  minor Q e f (A.2.2,B.2.2) (A.1,B.1) U.2.1 ∧
  minor Q e f (A.1,B.1) (A.2.1,B.2.1) U.2.2

/-- Expansion of det[A;B;C] along the last row using the usual unsigned
orientation. This definition uses no Hermitian form or adjoint. -/
def volume (Q : X → X → Prop) (e f : X) (A B C : X × X × X) (u : X) :=
  ∃ W x y z w, plain_wedge Q e f A B W ∧ Times Q e f C.1 W.1 x ∧
    Times Q e f C.2.1 W.2.1 y ∧ Times Q e f C.2.2 W.2.2 z ∧ Plus Q e f y z w ∧ Plus Q e f x w u

theorem volume_value (p : Spine Q e f o) (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (hc : hg_vector Q e C) : ∃ u, volume Q e f A B C u := by
  obtain ⟨s,_,pos,_⟩ := mg_sides_spine p
  obtain ⟨W,valid,g⟩ := wedge_value p s ha hb
  have h : plain_wedge Q e f A B W := ⟨g.1,oriented_pos p pos g.2.1,oriented_pos p pos g.2.2⟩
  obtain ⟨_,x'⟩ := p.product hc.1 valid.1
  obtain ⟨_,y'⟩ := p.product hc.2.1 valid.2.1
  obtain ⟨_,z'⟩ := p.product hc.2.2 valid.2.2
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,w'⟩ := ops.sum_exists p.origin (product_axis y') (product_axis z')
  obtain ⟨_,g⟩ := ops.sum_exists p.origin (product_axis x') w'.1
  exact ⟨_,_,_,_,_,_,h,x',y',z',w',g⟩

theorem volume_riesz (p : Spine Q e f o) (comm : Abelian Q e f)
    (l : pole Q e f s A B U) (v' : volume Q e f A B C u) : mg_form Q e f s C U u := by
  obtain ⟨W,_,_,_,_,w',a',b',c',add,total⟩ := v'
  obtain ⟨W',g,star⟩ := l
  have eq := minor_single p w'.1 g.1
  have sl : hg_slot Q e f C.1 U.1 _ := ⟨_,star.1.reverse p,eq ▸ a'⟩
  rcases mg_cases p s with pos|neg
  · have same : W=W' := hg_eq eq
      (minor_single p w'.2.1 (oriented_pos p pos g.2.1))
      (minor_single p w'.2.2 (oriented_pos p pos g.2.2))
    subst W'
    exact ⟨_,_,_,_,sl,⟨_,star.2.1.reverse p,b'⟩,⟨_,star.2.2.reverse p,c'⟩,add,
      (mg_pos p pos).mpr total⟩
  · have ops := Seed.moves p.incidence p.moves
    obtain ⟨_,b''⟩ := p.product (product_axes b').1 star.2.1.radial
    obtain ⟨_,c''⟩ := p.product (product_axes c').1 star.2.2.radial
    obtain ⟨_,diff⟩ := ops.sum_exists p.origin (product_axis b'') (product_axis c'')
    have ny := p.left_dist (minor_reverse p comm w'.2.1 (oriented_neg p comm neg g.2.1)) b' b'' (p.times_zero_right (product_axes b').1)
    have nz := p.left_dist (minor_reverse p comm w'.2.2 (oriented_neg p comm neg g.2.2)) c' c'' (p.times_zero_right (product_axes c').1)
    have zero := p.plus_medial add diff ny nz (ops.plus_zero (zero_axis p.origin) p.origin)
    have back := add_chain p (ops.commute p.origin zero) (ops.commute p.origin total)
      (ops.commute p.origin (ops.plus_zero (product_axis a') p.origin))
    exact ⟨_,_,_,_,sl,⟨_,star.2.1.reverse p,b''⟩,⟨_,star.2.2.reverse p,c''⟩,diff,(mg_neg p neg).mpr back⟩

theorem corrected_riesz (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C)
    (l : pole Q e f s A B U) : mg_form Q e f s C U u ↔ volume Q e f A B C u := by
  obtain ⟨_,val⟩ := volume_value p ha hb hc
  exact ⟨fun h => mg_unique p (volume_riesz p comm l val) h ▸ val,volume_riesz p comm l⟩

theorem swap_triple (p : Spine Q e f o) (comm : Abelian Q e f)
    (bc : Times Q e f b c i) (ac : Times Q e f a c j) (ai : Times Q e f a i k) :
    Times Q e f b j k := by
  obtain ⟨_,ab⟩ := p.product (product_axes ac).1 (product_axes bc).1
  exact hg_chain p (comm ab) ac (p.associate ab bc ai)

theorem cyclic_zero (p : Spine Q e f o) (comm : Abelian Q e f)
    {g : X} (l : minor Q e f (b,h) (c,g) i) (m' : minor Q e f (c,g) (a,d) j)
    (n : minor Q e f (a,d) (b,h) k)
    (ai : Times Q e f a i x) (bj : Times Q e f b j y) (ck : Times Q e f c k z)
    (yz : Plus Q e f y z w) (sum : Plus Q e f x w u) : u=o := by
  obtain ⟨_,_,bg,hc,t⟩ := l
  obtain ⟨_,_,cd,ga,v'⟩ := m'
  obtain ⟨_,_,ah,db,r⟩ := n
  obtain ⟨_,abg⟩ := p.product (product_axes ai).1 (product_axis bg)
  obtain ⟨_,bcd⟩ := p.product (product_axes bj).1 (product_axis cd)
  obtain ⟨_,cah⟩ := p.product (product_axes ck).1 (product_axis ah)
  have ax := p.left_dist t (swap_triple p comm ah (comm hc) cah) ai abg
  have by' := p.left_dist v' (swap_triple p comm bg (comm ga) abg) bj bcd
  have cz := p.left_dist r (swap_triple p comm cd (comm db) bcd) ck cah
  have ops := Seed.moves p.incidence p.moves
  exact ops.cancel p.origin (add_chain p ax sum (add_chain p by' yz cz))
    (ops.plus_zero (product_axis cah) p.origin)

theorem reverse_columns (comm : Abelian Q e f) (h : minor Q e f (a,b) (c,d) u) :
    minor Q e f (d,c) (b,a) u := by
  obtain ⟨_,_,x',y',z'⟩ := h
  exact ⟨_,_,comm x',comm y',z'⟩

theorem incident (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (l : pole Q e f s A B U) :
    mg_form Q e f s A U o ∧ mg_form Q e f s B U o := by
  obtain ⟨_,v'⟩ := volume_value p ha hb ha
  obtain ⟨_,v''⟩ := volume_value p ha hb hb
  have first := volume_riesz p comm l v'
  have second := volume_riesz p comm l v''
  obtain ⟨_,_,_,_,_,h,x',y',z',add,sum⟩ := v'
  obtain ⟨_,_,_,_,_,g,i',j',k',plus,total⟩ := v''
  exact ⟨cyclic_zero p comm h.1 h.2.1 h.2.2 x' y' z' add sum ▸ first,
    cyclic_zero p comm (reverse_columns comm g.1) (reverse_columns comm g.2.2)
      (reverse_columns comm g.2.1) i' k' j' ((Seed.moves p.incidence p.moves).commute p.origin plus) total ▸ second⟩

#print axioms plain_wedge
#print axioms volume
#print axioms volume_value
#print axioms volume_riesz
#print axioms corrected_riesz
#print axioms swap_triple
#print axioms cyclic_zero
#print axioms reverse_columns
#print axioms incident

end UnitExterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
