import ReturnUnitExteriorPole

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


theorem oriented_adj (p : Spine Q e f o) (comm : Abelian Q e f)
    (a : Adjoint Q e f L.1 R.1) (b : Adjoint Q e f L.2 R.2)
    (c : Adjoint Q e f M.1 S.1) (d : Adjoint Q e f M.2 S.2)
    (x : oriented Q e f s L M u) (y : oriented Q e f s R S v) : Adjoint Q e f u v := by
  rcases mg_cases p s with pos|neg
  · exact minor_adj p comm a b c d (oriented_pos p pos x) (oriented_pos p pos y)
  exact minor_adj p comm c d a b (oriented_neg p comm neg x) (oriented_neg p comm neg y)

theorem wedge_adj (p : Spine Q e f o) (comm : Abelian Q e f)
    (ac : hg_star Q e f A C) (bf : hg_star Q e f B F)
    (x : wedge Q e f s A B U) (y : wedge Q e f s C F V) : hg_star Q e f U V :=
  ⟨minor_adj p comm (L:=(A.2.1,B.2.1)) (M:=(A.2.2,B.2.2)) (R:=(C.2.1,F.2.1)) (S:=(C.2.2,F.2.2))
      ac.2.1 bf.2.1 ac.2.2 bf.2.2 x.1 y.1,
    oriented_adj p comm (L:=(A.2.2,B.2.2)) (M:=(A.1,B.1)) (R:=(C.2.2,F.2.2)) (S:=(C.1,F.1))
      ac.2.2 bf.2.2 ac.1 bf.1 x.2.1 y.2.1,
    oriented_adj p comm (L:=(A.1,B.1)) (M:=(A.2.1,B.2.1)) (R:=(C.1,F.1)) (S:=(C.2.1,F.2.1))
      ac.1 bf.1 ac.2.1 bf.2.1 x.2.2 y.2.2⟩

theorem mixed_oriented (p : Spine Q e f o) (comm : Abelian Q e f)
    (ah : scale Q e f a H L) (bh : scale Q e f b H R)
    (cj : scale Q e f c J M) (dj : scale Q e f d J S)
    (abcd : oriented Q e f s (a,b) (c,d) x) (hj : oriented Q e f s H J y)
    (xy : Times Q e f x y z) : mixed Q e f L R M S z := by
  rcases mg_cases p s with pos|neg
  · exact mixed_product p comm ah bh cj dj (oriented_pos p pos abcd) (oriented_pos p pos hj) xy
  exact mixed_reverse p (mixed_product p comm cj dj ah bh
    (oriented_neg p comm neg abcd) (oriented_neg p comm neg hj) xy)

theorem slot_times (p : Spine Q e f o) (star : Adjoint Q e f b c)
    (val : hg_slot Q e f a b u) : Times Q e f a c u := by
  obtain ⟨_,h,t⟩ := val
  exact adjoint_unique p h star ▸ t

theorem split_row (p : Spine Q e f o) (cu : hg_star Q e f C U) (fv : hg_star Q e f F V)
    (ac : mg_form Q e f s A C i) (af : mg_form Q e f s A F j) :
    ∃ L M N H, scale Q e f A.1 (U.1,V.1) L ∧ scale Q e f A.2.1 (U.2.1,V.2.1) M ∧
      scale Q e f A.2.2 (U.2.2,V.2.2) N ∧ row_sum Q e f M N H ∧ combine Q e f s L H (i,j) := by
  obtain ⟨a,b,c,d,x,y,z,add,sg⟩ := ac
  obtain ⟨a',b',c',d',x',y',z',add',sg'⟩ := af
  exact ⟨(a,a'),(b,b'),(c,c'),(d,d'),⟨slot_times p cu.1 x,slot_times p fv.1 x'⟩,
    ⟨slot_times p cu.2.1 y,slot_times p fv.2.1 y'⟩,⟨slot_times p cu.2.2 z,slot_times p fv.2.2 z'⟩,
    ⟨add,add'⟩,sg,sg'⟩

/-- Signed Cauchy–Binet in three coordinates. The two orientations of
each signed minor cancel in its product with the corresponding conjugate. -/
theorem cauchy_binet (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C) (hf : hg_vector Q e F)
    (left : wedge Q e f s A B U) (right : wedge Q e f s C F V)
    (g : mg_form Q e f s U V u) : pairing Q e f s A B C F u := by
  obtain ⟨C₁,cu,_⟩ := hg_star_exists p hc
  obtain ⟨F₁,fv,_⟩ := hg_star_exists p hf
  obtain ⟨_,_,dual⟩ := wedge_value p s
    (show hg_vector Q e C₁ from ⟨cu.1.1,cu.2.1.1,cu.2.2.1⟩)
    (show hg_vector Q e F₁ from ⟨fv.1.1,fv.2.1.1,fv.2.2.1⟩)
  have star := wedge_adj p comm cu fv right dual
  obtain ⟨_,_,ac⟩ := mg_value p s ha hc
  obtain ⟨_,_,af⟩ := mg_value p s ha hf
  obtain ⟨_,_,bc⟩ := mg_value p s hb hc
  obtain ⟨_,_,bf⟩ := mg_value p s hb hf
  obtain ⟨_,_,_,_,a0,a1,a2,at',as'⟩ := split_row p cu fv ac af
  obtain ⟨_,_,_,_,b0,b1,b2,bt,bs⟩ := split_row p cu fv bc bf
  obtain ⟨_,_,_,_,x,y,z,plus,sign⟩ := g
  have xy := two_blocks p comm a1 b1 a2 b2 at' bt left.1 dual.1 (slot_times p star.1 x)
  have zx := mixed_oriented p comm a2 b2 a0 b0 left.2.1 dual.2.1 (slot_times p star.2.1 y)
  have xz := mixed_oriented p comm a0 b0 a1 b1 left.2.2 dual.2.2 (slot_times p star.2.2 z)
  have ops := Seed.moves p.incidence p.moves
  have mix := mixed_sum p comm xz (mixed_reverse p zx) at' bt (ops.commute p.origin plus)
  exact ⟨_,_,_,_,ac,af,bc,bf,minor_combine p comm as' bs (minor_rank_one p comm a0 b0) xy mix
    (ops.commute p.origin (ops.plus_zero (hg_slot_axis x) p.origin)) sign⟩

/-- With the conjugate in the second slot, pairing the poles yields the
*reversed* exterior pairing. No nonzero requirements enter this identity. -/
theorem mixed_lagrange (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C) (hf : hg_vector Q e F)
    (l : pole Q e f s A B U) (r : pole Q e f s C F V) :
    mg_form Q e f s U V u ↔ pairing Q e f s C F A B u := by
  obtain ⟨W₁,w,h⟩ := l
  obtain ⟨W₂,t,k⟩ := r
  obtain ⟨_,_,g⟩ := mg_value p s
    (show hg_vector Q e W₂ from ⟨k.1.radial,k.2.1.radial,k.2.2.radial⟩)
    (show hg_vector Q e W₁ from ⟨h.1.radial,h.2.1.radial,h.2.2.radial⟩)
  have val := cauchy_binet p comm hc hf ha hb t w g
  have poles := mg_star_form p comm k h g
  exact ⟨fun k' => mg_unique p poles k' ▸ val,fun h' => pairing_unique p val h' ▸ poles⟩

theorem pole_norm (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (l : pole Q e f s A B U) :
    mg_form Q e f s U U u ↔ pairing Q e f s A B A B u :=
  mixed_lagrange p comm ha hb ha hb l l

#print axioms oriented_adj
#print axioms wedge_adj
#print axioms mixed_oriented
#print axioms slot_times
#print axioms split_row
#print axioms cauchy_binet
#print axioms mixed_lagrange
#print axioms pole_norm

end UnitExterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
