import NativeSeedCubeEquivalent

/-! The diagonal test at the constant output detects the reciprocal
sign whenever the unit has no self-incidence. If that test is ambiguous,
both incidence reconstructions still agree. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Plus Times Pairing AddPoint Same)
open PencilMoves (zero_axis product_axis signed_axis gram_axis)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z w a b c d u v k t : X} {s : Bool}

def Pole (K : X → X → X → Prop) :=
  ∃ o a, ConstantRow K o a ∧ KernelEdges K a a

def TableEdges (K : X → X → X → Prop) (x y : X) :=
  (Pole K ∧ NegativeEdges K x y) ∨ (¬ Pole K ∧ KernelEdges K x y)

def Rebuild (K : X → X → X → Prop) (x y z : X) :=
  ∃ o a, ConstantRow K o a ∧ ((Pole K ∧ Dual (TableEdges K) a false x y z) ∨
    (¬ Pole K ∧ Dual (TableEdges K) a true x y z))

theorem Equivalent.negative {K L : X → X → X → Prop}
    (g : Equivalent (KernelEdges K) (KernelEdges L)) :
    Equivalent (NegativeEdges K) (NegativeEdges L) :=
  fun x y => exists_congr fun o => exists_congr fun u =>
    and_congr (g.origin o) (and_congr (g.sum x u o) (g u y))

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem dual_constant (s : Bool) (x z : X) :
    ConstantRow (Dual Q e s) x z ↔ Origin Q x ∧ z=e := by
  cases s
  · exact h.negative_constant x z
  · exact h.constant x z

theorem table_unit (s : Bool) (a : X) : (∃ x, ConstantRow (Dual Q e s) x a) ↔ a=e := by
  obtain ⟨_,ho⟩ := h.reflection.origin
  exact ⟨fun ⟨_,r⟩ => ((h.dual_constant s _ _).mp r).2,
    fun eq => ⟨_,(h.dual_constant s _ _).mpr ⟨ho,eq⟩⟩⟩

theorem compact_pole : Pole (Dual Q e true) ↔ Q e e := by
  obtain ⟨_,ho⟩ := h.reflection.origin
  constructor
  · rintro ⟨_,a,row,edge⟩
    obtain rfl := ((h.constant _ _).mp row).2
    exact (h.direct_edges _ _).mpr edge
  · exact fun hit => ⟨_,e,(h.constant _ _).mpr ⟨ho,rfl⟩,(h.direct_edges _ _).mp hit⟩

theorem reciprocal_pole : Pole (Dual Q e false) := by
  obtain ⟨_,ho⟩ := h.reflection.origin
  exact ⟨_,e,(h.negative_constant _ _).mpr ⟨ho,rfl⟩,
    (h.negative_pole _ _).mpr (h.moves.unit_pairing h.reflection)⟩

theorem unit_split : Q e e ∨ ¬ Q e e := by
  obtain ⟨_,p,r,_⟩ := h.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,add⟩ := p.sum_exists ho (a:=e) (b:=e) (.inl rfl) (.inl rfl)
  have edge := h.toPanel.edge (p.unit_pairing r)
  rcases p.origin_split r add.1 with zero|nz
  · exact .inl (edge.mpr ⟨_,zero,add⟩)
  · right
    intro hit
    obtain ⟨_,hz,sum⟩ := edge.mp hit
    exact nz (p.single ho sum add ▸ hz)

theorem coincident (self : Q e e) :
    Equivalent (KernelEdges (Dual Q e true)) (KernelEdges (Dual Q e false)) := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,zero,ee⟩ := (h.toPanel.edge (p.unit_pairing r)).mp self
  intro x y
  apply (h.direct_edges x y).symm.trans
  apply Iff.trans _ (h.negative_pole x y).symm
  constructor
  · intro edge
    obtain ⟨_,pair⟩ := p.pairing_exists r pr x y
    obtain ⟨_,hz,sum⟩ := (h.toPanel.edge pair).mp edge
    exact p.cancel zero (p.zero_unique hz zero ▸ sum) ee ▸ pair
  · exact fun pair => (h.toPanel.edge pair).mpr ⟨_,zero,ee⟩

theorem table_edges (s : Bool) : Equivalent Q (TableEdges (Dual Q e s)) := by
  intro x y
  cases s
  · exact ⟨fun edge => .inl ⟨h.reciprocal_pole,(h.negative_edges x y).mp edge⟩,
      fun g => (h.negative_edges x y).mpr (g.resolve_right (fun t => t.1 h.reciprocal_pole)).2⟩
  · rcases h.unit_split with self|clean
    · have pole := h.compact_pole.mpr self
      have eq := (h.negative_edges x y).trans ((h.coincident self).negative x y).symm
      exact ⟨fun edge => .inl ⟨pole,eq.mp edge⟩,
        fun g => eq.mpr (g.resolve_right (fun t => t.1 pole)).2⟩
    · have fresh := fun p => clean (h.compact_pole.mp p)
      exact ⟨fun edge => .inr ⟨fresh,(h.direct_edges x y).mp edge⟩,
        fun g => (h.direct_edges x y).mpr (g.resolve_left (fun t => fresh t.1)).2⟩

theorem table_sign (ne : ¬ Q e e) (s : Bool) : Pole (Dual Q e s) ↔ s=false := by
  cases s
  · exact ⟨fun _ => rfl,fun _ => h.reciprocal_pole⟩
  · exact ⟨fun pole => False.elim (ne (h.compact_pole.mp pole)),fun g => Bool.noConfusion g⟩

theorem rebuild (ne : ¬ Q e e) (s : Bool) (x y z : X) :
    Rebuild (Dual Q e s) x y z ↔ Dual Q e s x y z := by
  obtain ⟨o,ho⟩ := h.reflection.origin
  have eq := (h.table_edges s).dual e s x y z
  constructor
  · rintro ⟨_,a,row,test⟩
    obtain rfl := ((h.dual_constant s _ _).mp row).2
    apply eq.mpr
    cases s
    · exact (test.resolve_right (fun t => t.1 h.reciprocal_pole)).2
    · exact (test.resolve_left (fun t => ne (h.compact_pole.mp t.1))).2
  · intro entry
    refine ⟨o,e,(h.dual_constant s _ _).mpr ⟨ho,rfl⟩,?_⟩
    cases s
    · exact .inl ⟨h.reciprocal_pole,eq.mp entry⟩
    · exact .inr ⟨fun p => ne (h.compact_pole.mp p),eq.mp entry⟩

#print axioms Pole
#print axioms TableEdges
#print axioms Rebuild
#print axioms dual_constant
#print axioms table_unit
#print axioms compact_pole
#print axioms reciprocal_pole
#print axioms unit_split
#print axioms coincident
#print axioms table_edges
#print axioms table_sign
#print axioms rebuild

end ReciprocalPanel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

