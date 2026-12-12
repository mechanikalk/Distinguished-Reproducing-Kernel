import NativePolarCoordinatesTurns
import NativePolarStability

/-! The point group, quarter turn and mirror as incidence relations.
On representatives use double negation of equality. The graphs
respect this relation, and equivalent outputs agree on incidence
in either argument. No functions choosing representatives are needed. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Grid Opposite AddPoint Pairing)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c u v o : X}

structure AdditiveSymmetry (Q : X → X → Prop) (e f : X) (S : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, S x y
  onto : ∀ y, ∃ x, S x y
  single : ∀ {x y z}, S x y → S x z → ¬ y≠z
  respects : ∀ {x y u v}, (¬ x≠u) → (¬ y≠v) → S x y → S u v
  additive : ∀ {x y z u v w}, AddPoint Q e f x y z → S x u → S y v →
    AddPoint Q e f u v w → S z w

structure RelationalOperators (Q : X → X → Prop) (e f : X) : Prop where
  observes : ∀ {x y}, (¬ x≠y) → ∀ z, (Q x z ↔ Q y z) ∧ (Q z x ↔ Q z y)
  zero : ∃ o, Origin Q o ∧ ∀ t, Origin Q t → t=o
  sum : ∀ x y, ∃ z, AddPoint Q e f x y z
  single : ∀ {x y z w}, AddPoint Q e f x y z → AddPoint Q e f x y w → ¬ z≠w
  respects : ∀ {x y z u v w}, (¬ x≠u) → (¬ y≠v) → (¬ z≠w) →
    AddPoint Q e f x y z → AddPoint Q e f u v w
  zero_add : ∀ {o}, Origin Q o → ∀ x, AddPoint Q e f o x x
  comm : ∀ {x y z}, AddPoint Q e f x y z → AddPoint Q e f y x z
  assoc : ∀ {x y z a b c}, AddPoint Q e f x y a → AddPoint Q e f y z b →
    (AddPoint Q e f a z c ↔ AddPoint Q e f x b c)
  solve : ∀ x z, ∃ y, AddPoint Q e f x y z ∧ ∀ t, AddPoint Q e f x t z → ¬ t≠y
  inverse : ∀ {o}, Origin Q o → ∀ x, ∃ y, AddPoint Q e f x y o ∧ AddPoint Q e f y x o ∧
    ∀ u v, AddPoint Q e f x u v ↔ AddPoint Q e f y v u
  turn : AdditiveSymmetry Q e f (Turn Q e f)
  mirror : AdditiveSymmetry Q e f (Mirror Q e f)
  square : ∀ {o x y z}, Origin Q o → Turn Q e f x y → Turn Q e f y z → AddPoint Q e f x z o
  fourth : ∀ {x y z u v}, Turn Q e f x y → Turn Q e f y z → Turn Q e f z u →
    Turn Q e f u v → ¬ x≠v
  reflect : ∀ {x y}, Mirror Q e f x y → Mirror Q e f y x
  anti_commute : ∀ {o x y z u v}, Origin Q o → Turn Q e f x y → Mirror Q e f x z →
    Mirror Q e f y u → Turn Q e f z v → AddPoint Q e f u v o

namespace PencilMoves
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
variable (hb : ¬ Box Q)
include p r

theorem replace_grid (n : ¬ x≠y) (g : Grid Q e f a b x) : Grid Q e f a b y := by
  obtain ⟨c,d,k⟩ := p.grid.cover y
  have ac := p.axis_stable r g.1 k.1 (fun ne => n (fun eq => ne (p.point_labels r (eq ▸ g) k).1))
  have bd := p.axis_stable r g.2.1 k.2.1 (fun ne => n (fun eq => ne (p.point_labels r (eq ▸ g) k).2))
  exact ac.symm ▸ bd.symm ▸ k

omit r in
private theorem opposite_output (h : Opposite Q e f a b) (k : Opposite Q e f a c) : b=c := by
  obtain ⟨_,ho,hu⟩ := h
  obtain ⟨_,hz,hv⟩ := k
  exact p.cancel ho hu (p.zero_unique hz ho ▸ hv)

include pr hb

theorem same_tests (n : ¬ x≠y) (z : X) : (Q x z ↔ Q y z) ∧ (Q z x ↔ Q z y) := by
  have edge := fun {u v t} (g : Pairing Q e f u v t) => p.edge_pairing r pr hb g
  constructor
  · obtain ⟨t,g⟩ := p.pairing_exists r pr x z
    apply (edge g).trans
    obtain ⟨_,_,_,_,_,_,_,_,gx,k⟩ := g
    exact (edge (u:=y) (v:=z) (t:=t) ⟨_,_,_,_,_,_,_,_,p.replace_grid r n gx,k⟩).symm
  · obtain ⟨t,g⟩ := p.pairing_exists r pr z x
    apply (edge g).trans
    obtain ⟨_,_,_,_,_,_,_,_,gz,gx,k⟩ := g
    exact (edge (u:=z) (v:=y) (t:=t) ⟨_,_,_,_,_,_,_,_,gz,p.replace_grid r n gx,k⟩).symm

theorem sum_not_distinct (h : AddPoint Q e f x y u) (k : AddPoint Q e f x y v) : ¬ u≠v := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,_,_,_,gx,gy,ha,hb',gu⟩ := h
  obtain ⟨_,_,_,_,_,_,kx,ky,hc,hd,gv⟩ := k
  obtain ⟨rfl,rfl⟩ := p.point_labels r gx kx
  obtain ⟨rfl,rfl⟩ := p.point_labels r gy ky
  obtain rfl := p.single ho ha hc
  obtain rfl := p.single ho hb' hd
  exact p.grid_not_distinct r pr hb gu gv

theorem solve_not_distinct (h : AddPoint Q e f x u y) (k : AddPoint Q e f x v y) : ¬ u≠v := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,g⟩ := p.point_inverse r pr hb ho x
  exact p.sum_not_distinct r pr hb ((g u y).mp h) ((g v y).mp k)

theorem four_turns (g : Turn Q e f x y) (k : Turn Q e f y z)
    (l : Turn Q e f z u) (m : Turn Q e f u v) : ¬ x≠v := by
  obtain ⟨_,ho⟩ := r.origin
  exact p.solve_not_distinct r pr hb (p.point_comm r (p.turn_square r ho g k))
    (p.turn_square r ho l m)

theorem relational_operators : RelationalOperators Q e f := by
  obtain ⟨o,ho⟩ := r.origin
  refine ⟨p.same_tests r pr hb,⟨o,ho,fun _ ht => p.zero_unique ht ho⟩,p.point_add r,
    p.sum_not_distinct r pr hb,?_,p.point_zero,p.point_comm r,?_,?_,p.point_inverse r pr hb,
    ⟨p.turn_exists r,?_,?_,?_,p.turn_add r pr hb⟩,
    ⟨p.mirror_exists r,?_,?_,?_,p.mirror_add r pr hb⟩,
    p.turn_square r,p.four_turns r pr hb,p.mirror_back,p.mirror_turn r⟩
  · rintro _ _ _ _ _ _ nx ny nz ⟨_,_,_,_,_,_,gx,gy,u,v,gz⟩
    exact ⟨_,_,_,_,_,_,p.replace_grid r nx gx,p.replace_grid r ny gy,u,v,p.replace_grid r nz gz⟩
  · intro x y z a b c ha hbc
    exact ⟨p.point_assoc r pr hb ha hbc,fun h => p.point_comm r
      (p.point_assoc r pr hb (p.point_comm r hbc) (p.point_comm r ha) (p.point_comm r h))⟩
  · intro x z
    obtain ⟨y,hy⟩ := p.point_solve r x z
    exact ⟨y,hy,fun _ ht => p.solve_not_distinct r pr hb ht hy⟩
  · intro x
    obtain ⟨y,g⟩ := p.turn_exists r x
    obtain ⟨z,k⟩ := p.turn_exists r y
    obtain ⟨u,l⟩ := p.turn_exists r z
    obtain ⟨v,m⟩ := p.turn_exists r u
    have n := p.four_turns r pr hb g k l m
    obtain ⟨_,_,_,gu,neg,gv⟩ := m
    exact ⟨u,_,_,_,gu,neg,p.replace_grid r (fun ne => n (Ne.symm ne)) gv⟩
  · rintro _ _ _ ⟨_,_,_,gx,a,gy⟩ k
    obtain ⟨_,b,gz⟩ := p.turn_grid r gx k
    obtain rfl := p.opposite_output a b
    exact p.grid_not_distinct r pr hb gy gz
  · rintro _ _ _ _ nx ny ⟨_,_,_,gx,k,gy⟩
    exact ⟨_,_,_,p.replace_grid r nx gx,k,p.replace_grid r ny gy⟩
  · intro x
    obtain ⟨y,g⟩ := p.mirror_exists r x
    exact ⟨y,p.mirror_back g⟩
  · rintro _ _ _ ⟨_,_,_,gx,a,gy⟩ k
    obtain ⟨_,b,gz⟩ := p.mirror_grid r gx k
    obtain rfl := p.opposite_output a b
    exact p.grid_not_distinct r pr hb gy gz
  · rintro _ _ _ _ nx ny ⟨_,_,_,gx,k,gy⟩
    exact ⟨_,_,_,p.replace_grid r nx gx,k,p.replace_grid r ny gy⟩

#print axioms AdditiveSymmetry
#print axioms RelationalOperators
#print axioms replace_grid
#print axioms same_tests
#print axioms sum_not_distinct
#print axioms solve_not_distinct
#print axioms four_turns
#print axioms relational_operators
end PencilMoves
end Concise.NativeIncidenceDiagram
