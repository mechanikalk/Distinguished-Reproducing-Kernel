import SignedMatch
import SignedMate
import ReturnRowIndex

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Every compact output also occurs in the scalar part of the unit
    column. Single-valuedness on that part suffices for the whole table. -/
theorem hs_name_single (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) :
    (∀ a, Aligned Q e a → ∀ z t, K a e z → K a e t → z=t) ↔
      ∀ x y z t, K x y z → K x y t → z=t := by
  constructor
  · intro one x y z t h j
    obtain ⟨a,xy,p⟩ := (k x y z).mp h
    obtain ⟨b,xy',q⟩ := (k x y t).mp j
    have scalar := ap_scalar w xy.1
    have moved := hs_shift_move w q (am_rev (ap_unique w xy xy')) am_refl
    exact one a xy.1 z t ((k a e z).mpr ⟨a,scalar,p⟩) ((k a e t).mpr ⟨a,scalar,moved⟩)
  exact fun one a _ => one a e

/-- The input at the negative probe supplies the second face, including
    the zero case of the reciprocal. -/
theorem hs_name_match (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (pn : IntrinsicSum Q p n o) (px : K p x r) (py : K p y r)
    (nx : K n x s) (ny : K n y s) :
    hs_match (ac_compact Q e o) (ac_partner Q e o) p x p y := by
  have hx := (k n x s).mp nx
  have hy := (k n y s).mp ny
  obtain ⟨v,_,recip⟩ := (hs_opposite_back w (an_swap w pn)).mp hx
  have inv := hs_inverse_flip w recip
  exact ⟨⟨r,(k p x r).mp px,(k p y r).mp py⟩,v,
    (hs_opposite_cells w pn).mpr ⟨s,hx,inv⟩,
    (hs_opposite_cells w pn).mpr ⟨s,hy,inv⟩⟩

/-- A four-entry observation at p, -p, 2p, -2p detects the coordinate
    against p. The probes are fixed before x is supplied. -/
theorem hs_name_probe (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (one : ∀ x y z t, K x y z → K x y t → z=t) (p : X) :
    ∃ F : X → (X × X × X × X) → Prop, (∀ x, ∃ v, F x v) ∧
      (∀ {x y v u}, F x v → F y u → SameRow Q x y → v=u) ∧
      ∀ {x y v a}, F x v → F y v → ap_value Q e o x p a → ap_value Q e o y p a := by
  have g := an_group w
  obtain ⟨n,pn,_⟩ := g.inverse p
  obtain ⟨t,pp⟩ := g.reversible.total p p
  obtain ⟨b,tb,_⟩ := g.inverse t
  let F := fun (x : X) (v : X × X × X × X) =>
    K p x v.1 ∧ K n x v.2.1 ∧ K t x v.2.2.1 ∧ K b x v.2.2.2
  refine ⟨F,?_,?_,?_⟩
  · intro x
    have read (a : X) : ∃ r, K a x r := by
      obtain ⟨r,h,_⟩ := (ac_total w a x).1
      exact ⟨r,(k a x r).mpr h⟩
    obtain ⟨i,hi⟩ := read p
    obtain ⟨j,hj⟩ := read n
    obtain ⟨l,hl⟩ := read t
    obtain ⟨m,hm⟩ := read b
    exact ⟨(i,j,l,m),hi,hj,hl,hm⟩
  · intro x y v u h j row
    have eq {a r s : X} (ar : K a x r) (as' : K a y s) : r=s :=
      one a y r s ((k a y r).mpr ((ac_move w am_refl row am_refl).1
        ((k a x r).mp ar))) as'
    exact Prod.ext (eq h.1 j.1) (Prod.ext (eq h.2.1 j.2.1)
      (Prod.ext (eq h.2.2.1 j.2.2.1) (eq h.2.2.2 j.2.2.2)))
  intro x y v a h j xp
  obtain ⟨c,_,ac,ca,_⟩ := am_star_total w xp.1
  have base := hs_name_match w k pn h.1 j.1 h.2.1 j.2.1
  have twice := hs_name_match w k tb h.2.2.1 j.2.2.1 h.2.2.2 j.2.2.2
  exact ap_swap w (hs_match_twice w (ap_swap w xp ac) pp pp base twice) ca

/-- Put the two coordinates together. The output type here is explicit
    and does not require a representative for any row. -/
theorem hs_name_eight (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (one : ∀ a, Aligned Q e a → ∀ z t, K a e z → K a e t → z=t) :
    ∃ F : X → ((X × X × X × X) × (X × X × X × X)) → Prop,
      (∀ x, ∃ v, F x v) ∧
        ∀ x y v u, F x v → F y u → (SameRow Q x y ↔ v=u) := by
  have all := (hs_name_single w k).mp one
  obtain ⟨F,ft,fe,fr⟩ := hs_name_probe w k all e
  obtain ⟨G,gt,ge,gr⟩ := hs_name_probe w k all f
  refine ⟨fun x v => F x v.1 ∧ G x v.2,?_,?_⟩
  · intro x
    obtain ⟨v,h⟩ := ft x
    obtain ⟨u,j⟩ := gt x
    exact ⟨(v,u),h,j⟩
  intro x y v u h j
  refine ⟨fun row => Prod.ext (fe h.1 j.1 row) (ge h.2 j.2 row),?_⟩
  intro eq
  cases eq
  obtain ⟨a,b,xa,xb,read⟩ := ah_coordinates w x
  exact (read y).mpr ⟨fr h.1 j.1 xa,gr h.2 j.2 xb⟩

theorem hs_name_index (s : rax_solution (Links K) e K L)
    (one : ∀ a, Aligned (Links K) e a → ∀ z t, K a e z → K a e t → z=t) :
    rw_indexed (Links K) := by
  obtain ⟨o,f,M,D,P,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨F,total,read⟩ := hs_name_eight w k one
  exact ⟨_,F,total,read⟩

#print axioms hs_name_single
#print axioms hs_name_match
#print axioms hs_name_probe
#print axioms hs_name_eight
#print axioms hs_name_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
