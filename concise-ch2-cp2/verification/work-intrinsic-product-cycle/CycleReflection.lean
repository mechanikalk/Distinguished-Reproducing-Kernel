import RangeReturn


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

open NativeIncidencePlane (Grid)

/-- Swap the two recovered coefficients, without choosing representatives. -/
def Exchange (Q : X → X → Prop) (e f x y : X) :=
  ∃ a b, Grid Q e f a b x ∧ Grid Q e f b a y

theorem exchange_reverse (h : Exchange Q e f x y) : Exchange Q e f y x := by
  obtain ⟨a,b,g,k⟩ := h
  exact ⟨b,a,k,g⟩

theorem exchange_total (p : Spine Q e f o) (x : X) : ∃ y, Exchange Q e f x y := by
  obtain ⟨a,b,g⟩ := p.cover x
  obtain ⟨y,h⟩ := p.incidence.make p.moves g.2.1 g.1
  exact ⟨y,a,b,g,h⟩

theorem exchange_coords (p : Spine Q e f o) (h : Exchange Q e f x y)
    (g : Grid Q e f a b x) : Grid Q e f b a y := by
  obtain ⟨_,_,l,r⟩ := h
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves l g (fun _ => Iff.rfl)
  exact r

/-- The graph induces a well-defined involution on rows. -/
theorem exchange_rows (p : Spine Q e f o) (h : Exchange Q e f x y)
    (k : Exchange Q e f u v) (same : SameRow Q x u) : SameRow Q y v := by
  obtain ⟨_,_,a,b⟩ := h
  obtain ⟨_,_,c,d⟩ := k
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves a c same
  exact p.labels b d

theorem exchange_add (p : Spine Q e f o) (h : Exchange Q e f x u)
    (k : Exchange Q e f y v) (l : Exchange Q e f z w) :
    IntrinsicSum Q x y z ↔ IntrinsicSum Q u v w := by
  have keep {x y z u v w : X} (hx : Exchange Q e f x u) (hy : Exchange Q e f y v)
      (hz : Exchange Q e f z w) (s : IntrinsicSum Q x y z) : IntrinsicSum Q u v w := by
    obtain ⟨_,_,_,_,_,_,a,b,c,d,r⟩ := (p.incidence.intrinsic_sum p.moves _ _ _).mpr s
    exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
      ⟨_,_,_,_,_,_,exchange_coords p hx a,exchange_coords p hy b,d,c,exchange_coords p hz r⟩
  exact ⟨keep h k l,keep (exchange_reverse h) (exchange_reverse k) (exchange_reverse l)⟩

theorem exchange_scale (p : Spine Q e f o) (h : Exchange Q e f x u)
    (k : Exchange Q e f y v) (a : X) :
    ProjectiveScale Q e a x y ↔ ProjectiveScale Q e a u v := by
  have keep {x y u v : X} (hx : Exchange Q e f x u) (hy : Exchange Q e f y v)
      (s : ProjectiveScale Q e a x y) : ProjectiveScale Q e a u v := by
    obtain ⟨ra,_,_,_,_,g,l,r,t⟩ := (p.incidence.projective_scale p.moves _ _ _).mp s
    exact (p.incidence.projective_scale p.moves _ _ _).mpr
      ⟨ra,_,_,_,_,exchange_coords p hx g,r,l,exchange_coords p hy t⟩
  exact ⟨keep h k,keep (exchange_reverse h) (exchange_reverse k)⟩

theorem exchange_pair (p : Spine Q e f o) (h : Exchange Q e f x u)
    (k : Exchange Q e f y v) (t : X) :
    Projective.pairing Q e x y t ↔ Projective.pairing Q e u v t := by
  obtain ⟨_,_,gx,gu⟩ := h
  obtain ⟨_,_,gy,gv⟩ := k
  obtain ⟨_,c⟩ := adjoint_exists p gy.1
  obtain ⟨_,d⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,a⟩ := p.product gx.1 c.1
  obtain ⟨_,b⟩ := p.product gx.2.1 d.1
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,sum⟩ := op.sum_exists p.origin (product_axis a) (product_axis b)
  have xy := pair_grid p gx gy c d a b sum
  have uv := pair_grid p gu gv d c b a (op.commute p.origin sum)
  exact ⟨fun ht => pair_unique p xy ht ▸ uv,fun ht => pair_unique p uv ht ▸ xy⟩

theorem exchange_adjoint (p : Spine Q e f o) (h : Exchange Q e f x u)
    (k : Exchange Q e f y v) (t : X) :
    Projective.pairing Q e u y t ↔ Projective.pairing Q e x v t :=
  exchange_pair p (exchange_reverse h) k t

theorem exchange_table (law : ReturnsAt K e f o) (h : Exchange (Links K) e f x u)
    (k : Exchange (Links K) e f y v) (t : X) : K x y t ↔ K u v t := by
  obtain ⟨p,_,_,ag⟩ := Release.geometry law
  refine (ag _ _ _).trans (Iff.trans ?_ (ag _ _ _).symm)
  exact exists_congr fun _ => and_congr
    (exists_congr fun z => and_congr (exchange_pair p h k z) Iff.rfl) Iff.rfl

/-- A nonscalar linear self-adjoint operator on the whole comparison table.
    Its square fixes every row, and the original kernel values are unchanged. -/
theorem reflection (law : ReturnsAt K e f o) :
    let Q := Links K
    let H := Exchange Q e f
    (∀ x, ∃ y, H x y) ∧ (∀ y, ∃ x, H x y) ∧ H e f ∧ H f e ∧ e ≠ f ∧
    (∀ a, ¬ ProjectiveScale Q e a e f) ∧
    (∀ x u z, H x u → H u z → SameRow Q x z) ∧
    (∀ x y z u v w, H x u → H y v → H z w → (IntrinsicSum Q x y z ↔ IntrinsicSum Q u v w)) ∧
    (∀ x y u v a, H x u → H y v → (ProjectiveScale Q e a x y ↔ ProjectiveScale Q e a u v)) ∧
    (∀ x y u v t, H x u → H y v → (Projective.pairing Q e u y t ↔ Projective.pairing Q e x v t)) ∧
    ∀ x y u v t, H x u → H y v → (K x y t ↔ K u v t) := by
  intro Q H
  have p := (Release.geometry law).1
  have ge := p.row_zero (x:=e) (.inl rfl)
  have gf := p.incidence.mark p.origin
  have ef : H e f := ⟨e,o,ge,gf⟩
  refine ⟨exchange_total p,?_,ef,exchange_reverse ef,?_,?_,?_,
    fun _ _ _ _ _ _ h k l => exchange_add p h k l,
    fun _ _ _ _ a h k => exchange_scale p h k a,
    fun _ _ _ _ t h k => exchange_adjoint p h k t,
    fun _ _ _ _ t h k => exchange_table law h k t⟩
  · intro y
    obtain ⟨x,h⟩ := exchange_total p y
    exact ⟨x,exchange_reverse h⟩
  · intro eq
    have same : SameRow Q e f := fun _ => eq ▸ Iff.rfl
    exact p.unit (p.height ge gf same ▸ p.origin)
  · intro a sc
    obtain ⟨ra,_,_,_,_,g,_,mul,t⟩ := (p.incidence.projective_scale p.moves _ _ _).mp sc
    obtain rfl := p.height g ge (fun _ => Iff.rfl)
    obtain rfl := p.height t gf (fun _ => Iff.rfl)
    exact p.unit (p.incidence.rays.single (p.times_zero_right ra) mul ▸ p.origin)
  intro x u z h k
  exact exchange_rows p (exchange_reverse h) k (fun _ => Iff.rfl)

#print axioms Exchange
#print axioms exchange_reverse
#print axioms exchange_total
#print axioms exchange_coords
#print axioms exchange_rows
#print axioms exchange_add
#print axioms exchange_scale
#print axioms exchange_pair
#print axioms exchange_adjoint
#print axioms exchange_table
#print axioms reflection

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle
