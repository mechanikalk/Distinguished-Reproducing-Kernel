import NativeOrbitReturnBase

/-! A simultaneous fixed point lies off the moving unit orbit. This forces paired motions to fix it as well. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

theorem fixed_aligned (a : Orient K e) (c : TableCentre K x) : Aligned (Links K) e x := by
  obtain ⟨_,⟨_,d,xy⟩,_,r,h⟩ := a x
  have row := (Transport.links d).same_row xy (c _ d)
  exact ⟨_,r,fun t => (h t).trans (row t)⟩

theorem fixed_omitted (c : TableCentre K x) (sw : StableSwap K e f)
    (apart : ¬ Partner K f e) : ¬ Partner K e x := by
  obtain ⟨_,d,_,fe,_⟩ := sw
  have xx := c _ d
  rintro ⟨_,_,m,ex⟩
  exact apart ⟨_,_,linked_join (linked_transfer d m) (linked_reverse m),
    x,⟨e,x,fe,ex,xx⟩,ex⟩

theorem fixed_pair (a : Aligned (Links K) e o) (g : AxisOrbit K e o)
    (gap : ¬ Partner K e o) (p : LinkedPair K M N) : M o o := by
  obtain ⟨x,h⟩ := p.1.1 o
  rcases g.1 x ((p.1.2.2 h e).mp a) with rfl|⟨_,_,m,ex⟩
  · exact h
  exact False.elim (gap ⟨_,_,linked_join m (linked_reverse p),_,ex,h⟩)

theorem OrbitEquation.fixed_unique (g : OrbitEquation K e f o) (s : Productive K e f o)
    (ne : o ≠ e) (axis : AxisOrbit K e o) (a : Orient K e) (sw : StableSwap K e f)
    (c : TableCentre K x) : x=o :=
  (axis.1 x (fixed_aligned a c)).resolve_right (fixed_omitted c sw (g.apart s ne))

theorem fixed_disjoint (c : TableCentre K o) (a : Orient K e) (thin : Thin (Links K))
    (ne : o ≠ e) : ¬ ∃ y, Links K e y ∧ Links K o y := by
  obtain ⟨_,rfl|v,h⟩ := fixed_aligned a c
  · exact False.elim (thin (fun t => (h t).symm) ne)
  exact fun ⟨y,l,r⟩ => v ⟨y,l,(h y).mpr r⟩

theorem fixed_self (c : TableCentre K o) (a : Orient K e) (sw : StableSwap K e f)
    (thin : Thin (Links K)) (ne : o ≠ e) (lo : Same (Links K) f o e) :
    (¬ Links K o o) ∧ ¬ Links K o e := by
  have no := fixed_disjoint c a thin ne
  obtain ⟨_,d,_,fe,_⟩ := sw
  have b := Transport.links d
  have r : Radial (Links K) f o := .inr (by
    rintro ⟨j,x,y⟩
    obtain ⟨_,t⟩ := d.1 j
    exact no ⟨_,(b.edge fe t).mp x,(b.edge (c _ d) t).mp y⟩)
  have eq := lo _ r
  exact ⟨fun h => no ⟨_,eq.mp h,h⟩,fun h => no ⟨_,links_swap h,eq.mpr (links_swap h)⟩⟩

#print axioms fixed_aligned
#print axioms fixed_omitted
#print axioms fixed_pair
#print axioms OrbitEquation.fixed_unique
#print axioms fixed_disjoint
#print axioms fixed_self
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
