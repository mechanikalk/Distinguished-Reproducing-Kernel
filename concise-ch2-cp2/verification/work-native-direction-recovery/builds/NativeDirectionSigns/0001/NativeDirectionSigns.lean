import NativeDirectionTable

/-! The two tables recover the same incidence and have the same actions,
including the selected motions. The constant-row test distinguishes the
signs, with an explicit difference on the diagonal. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
variable {X : Type} {Q : X → X → Prop} {e f : X}
variable {K L A : X → X → X → Prop}

structure SignComparison (K L : X → X → X → Prop) : Prop where
  raw : Raw K ∧ Raw L
  edges : Equivalent (TableEdges K) (TableEdges L)
  actions : ∀ S, TableAction K S ↔ TableAction L S
  selections : ∀ S, TableSelected K S ↔ TableSelected L S
  movable : ∀ x y, Movable K x y ↔ Movable L x y
  diagonal : ∀ x y, Diagonal K x y ↔ Diagonal L x y
  compact : ¬ Pole K
  reciprocal : Pole L
  witness : ∃ x z, L x x z ∧ ¬ K x x z

theorem SignComparison.distinct (h : SignComparison K L) : ¬ Agree K L :=
  fun g => h.compact (g.pole.mpr h.reciprocal)

theorem compare_signs (d : PlaneData Q e f) (a : Agree K (Dual Q e true))
    (b : Agree L (Dual Q e false)) : SignComparison K L := by
  obtain ⟨i,m⟩ := plane_iff.mp d
  have p := m.panel
  have u := m.bootstrap
  have eq := movable_iff p u.clean true a false b
  refine ⟨⟨raw_iff.mpr ⟨_,_,_,_,_,m,a⟩,raw_iff.mpr ⟨_,_,_,_,_,m,b⟩⟩,
    fun x y => (a.table x y).trans (((p.table_edges true x y).symm.trans
      (p.table_edges false x y)).trans (b.table x y).symm),
    fun _ => same_actions p (p.no_return u.clean) true a false b,
    fun _ => (selected_iff p u.clean true a).trans (selected_iff p u.clean false b).symm,
    eq,fun x y => (orbits p true a u.definite x y).symm.trans
      ((eq x y).trans (orbits p false b u.definite x y)),
    fun pole => u.clean e (p.compact_pole.mp (a.pole.mp pole)),
    b.pole.mpr p.reciprocal_pole,?_⟩
  obtain ⟨z,w,v,r⟩ := (p.negative_pole e e).mpr (p.moves.unit_pairing p.reflection)
  have row := (p.dual_constant true z w).mpr ((p.dual_constant false z w).mp r)
  exact ⟨e,z,(b e e z).mpr v,fun g =>
    u.clean e ((p.direct_edges e e).mpr ⟨z,w,(a e e z).mp g,row⟩)⟩

theorem PlaneData.signs (d : PlaneData Q e f) :
    SignComparison (Dual Q e true) (Dual Q e false) :=
  compare_signs d (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)

theorem Reading.signs (r : Reading Q e A) (d : PlaneData Q e f) :
    SignComparison (Flow.Signed A true) (Flow.Signed A false) :=
  compare_signs d (r.arithmetic.signed true) (r.arithmetic.signed false)

theorem Observed.signs (h : Observed A) :
    SignComparison (Flow.Signed A true) (Flow.Signed A false) := by
  obtain ⟨_,_,d,_,r,_⟩ := h.solution
  exact r.signs d

#print axioms SignComparison
#print axioms SignComparison.distinct
#print axioms compare_signs
#print axioms PlaneData.signs
#print axioms Reading.signs
#print axioms Observed.signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
