import RangeCover
import RangeStrict


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

variable {S T : X → Prop} {q g i' j' : X} {n : Nat}

/-- The closed test forces the scale to be a nonzero norm square
    whenever it reads even one point. -/
theorem visible_scale (law : ReturnsAt K e f o) (h : History.Visible K e f m x) :
    SquareValue (Links K) e f m ∧ ¬ Origin (Links K) m := by
  obtain ⟨_,_,_,_,hj,_,resp,mw,eu⟩ := h
  exact scale_positive law hj resp mw eu

/-- Equality in the bound is forced on the first diagonal. -/
theorem saturates (law : ReturnsAt K e f o) (kx : K x x a) (ky : K y y b)
    (k : K x y m) (hx : History.Visible K e f m x) (hy : History.Visible K e f m y) : a=m := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨sm,nm⟩ := visible_scale law hx
  have sa := (diagonal law kx).1
  have ra := (norm_square_fixed p sa).1
  have rm := (norm_square_fixed p sm).1
  rcases axis_split p ra rm with eq|ne
  · exact eq
  obtain ⟨u,prod⟩ := p.product ra (norm_square_fixed p (diagonal law ky).1).1
  obtain ⟨v,sq⟩ := p.product rm rm
  have am := (History.visible_iff law kx).mp hx
  have bm := (History.visible_iff law ky).mp hy
  have lt := strict_products p anc ab sa sm nm ⟨(norm_test p anc _ _).mpr am,ne⟩ bm prod sq
  have vu := gram_table law kx ky k (pair_square p sm sq) prod
  exact (lt.2 (norm_antisymm p ((norm_test p anc _ _).mp lt.1) vu)).elim

/-- No maximum is assumed to exist. Availability of a resolving label
    after one step is equivalent to attainment of a greatest radius. -/
theorem next_iff (law : ReturnsAt K e f o) :
    (Growth.Step K S m ∧ ∀ x, S x → History.Visible K e f m x) ↔
    ∃ x, S x ∧ K x x m ∧ ∀ y, S y → Precedes K y x := by
  constructor
  · rintro ⟨old|⟨x,y,sx,sy,k⟩,all⟩
    · have sm := (visible_scale law (all m old)).1
      exact (escape law old ((response_iff law sm).mp all)).elim
    obtain ⟨a,_,kx,_⟩ := Release.rises law x
    obtain ⟨b,_,ky,_⟩ := Release.rises law y
    have km : K x x m := saturates law kx ky k (all x sx) (all y sy) ▸ kx
    exact ⟨x,sx,km,(recovered law km).mp all⟩
  rintro ⟨x,sx,kx,top⟩
  exact ⟨.inr ⟨x,x,sx,sx,kx⟩,(recovered law kx).mpr top⟩

def Interior (K : X → X → X → Prop) (e f m x : X) : Prop :=
  ∃ (i j : Nat) (w u : X), 1 ≤ j ∧ Decays K e f i j ∧ Temperature.Response K e f x i j w ∧
    Times (Links K) e f m w u ∧ NormBelow (Links K) e f e u

theorem closed_of_interior (law : ReturnsAt K e f o) (h : Interior K e f m x) :
    History.Visible K e f m x := by
  obtain ⟨i,j,w,u,hj,dec,resp,mw,eu⟩ := h
  exact ⟨i,j,w,u,hj,Nat.le_of_lt ((sharp law).mp dec),resp,mw,eu⟩

/-- Even independent temperature choices for different points cannot
    make one step suffice on a state with a noncentral point. -/
theorem interior_iff (law : ReturnsAt K e f o) :
    (Growth.Step K S m ∧ ∀ x, S x → Interior K e f m x) ↔
      (∃ x, S x) ∧ (∀ x, S x → ∀ y, Precedes K x y) ∧ m=e := by
  obtain ⟨p,anc,_⟩ := geometry law
  constructor
  · rintro ⟨sm,all⟩
    obtain ⟨x,sx,row,top⟩ := (next_iff law).mp
      ⟨sm,fun y sy => closed_of_interior law (all y sy)⟩
    obtain ⟨i,j,w,u,hj,dec,resp,mw,eu⟩ := all x sx
    have rm := (norm_square_fixed p (diagonal law row).1).1
    rcases axis_split p rm (show Radial (Links K) e e from .inl rfl) with eq|ne
    · have low := (least law).mpr ((ball_compact_unit law row).mp eq)
      exact ⟨⟨x,sx⟩,fun y sy z => chain law (top y sy) (low z),eq⟩
    have nx : ¬ Origin (Links K) x := fun hx => ne ((ball_compact_unit law row).mpr hx)
    exact ((strict_bound law nx row hj dec resp mw eu).2 rfl).elim
  rintro ⟨⟨x,sx⟩,all,eq⟩
  subst m
  have xo := p.pin ((least law).mp (all x sx))
  subst x
  refine ⟨.inr ⟨o,o,sx,sx,law.1.1 o⟩,?_⟩
  intro y sy
  have yo := p.pin ((least law).mp (all y sy))
  subst y
  exact ⟨2,1,e,e,Nat.le_refl 1,(sharp law).mpr (Nat.le_refl 2),(represented law).mpr (reference law 2),
    p.unit_left (.inl rfl),norm_refl p (.inl rfl)⟩

#print axioms visible_scale
#print axioms saturates
#print axioms next_iff
#print axioms Interior
#print axioms closed_of_interior
#print axioms interior_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
