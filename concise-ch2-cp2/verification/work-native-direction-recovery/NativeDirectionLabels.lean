import NativeDirectionIncidence

/-! An action preserving the pairing preserves all output labels
of either signed table. In the reciprocal sign, translate a column
to its opposite when comparing rows. To recover the incidence action
transport the intrinsic sum in the table's own edge relation. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin Pairing)
variable {X : Type} {Q S : X → X → Prop} {K : X → X → X → Prop}
variable {e f i x y z u v : X}

theorem table_bridge (act : TableAction K S) : Bridge (TableEdges K) (TableEdges K) S := by
  have d : Bridge (KernelEdges K) (KernelEdges K) S :=
    ⟨act.total,act.onto,fun sx sy => KeepsLabels.edges act.compares sx sy⟩
  have transport {T : X → X → Prop} (g : Bridge (KernelEdges K) (KernelEdges K) T)
      {x y u v} (sx : T x u) (sy : T y v) : NegativeEdges K x y → NegativeEdges K u v := by
    rintro ⟨o,a,zero,add,edge⟩
    obtain ⟨_,so⟩ := g.left o
    obtain ⟨_,sa⟩ := g.left a
    exact ⟨_,_,(g.origin so).mp zero,(g.intrinsic sx sa so).mp add,(g.edge sa sy).mp edge⟩
  refine ⟨act.total,act.onto,?_⟩
  intro x y u v sx sy
  have neg : NegativeEdges K x y ↔ NegativeEdges K u v :=
    ⟨transport d sx sy,transport d.flip sx sy⟩
  exact or_congr (and_congr Iff.rfl neg) (and_congr Iff.rfl (d.edge sx sy))

variable (p : ReciprocalPanel Q e f i) (b : Bool) (a : Agree K (Dual Q e b))
include p b a

theorem label_bridge (act : TableAction K S) : Bridge Q Q S := by
  have edges (x y : X) : Q x y ↔ TableEdges K x y :=
    (p.table_edges b x y).trans (a.table x y).symm
  exact ⟨act.total,act.onto,fun sx sy =>
    (edges _ _).trans (((table_bridge act).edge sx sy).trans (edges _ _).symm)⟩

theorem label_rows (x y : X) : SameRow (KernelEdges K) x y ↔ SameRow Q x y := by
  have match_rows {A B C D : Prop} (l : A ↔ B) (r : C ↔ D) : (A ↔ C) ↔ (B ↔ D) :=
    ⟨fun h => l.symm.trans (h.trans r),fun h => l.trans (h.trans r.symm)⟩
  have dual : SameRow (KernelEdges K) x y ↔ SameRow (KernelEdges (Dual Q e b)) x y :=
    forall_congr' fun t => match_rows (a.edges x t) (a.edges y t)
  apply dual.trans
  cases b
  · obtain ⟨o,ho⟩ := p.reflection.origin
    constructor
    · intro row z
      obtain ⟨_,add⟩ := p.moves.point_solve p.reflection z o
      exact (p.opposite_column ho add x).trans ((row _).trans (p.opposite_column ho add y).symm)
    · intro row z
      obtain ⟨_,add⟩ := p.moves.point_solve p.reflection z o
      have col := p.opposite_column ho (p.moves.point_comm p.reflection add)
      exact (col x).symm.trans ((row _).trans (col y))
  · exact forall_congr' fun t => match_rows (p.direct_edges x t).symm (p.direct_edges y t).symm

theorem action_of_pair (act : PairAction Q e f S) : TableAction K S := by
  refine ⟨act.total,act.onto,fun l r => act.respects ((label_rows p b a _ _).mp l)
    ((label_rows p b a _ _).mp r),?_⟩
  intro x y u v sx sy z
  refine (a _ _ _).trans (Iff.trans ?_ (a _ _ _).symm)
  have form (w) : Projective.form Q e b x y w ↔ Projective.form Q e b u v w :=
    (p.form_iff _ _ _ _).trans ((Flow.move_form act sx sy).trans (p.form_iff _ _ _ _).symm)
  exact exists_congr fun w => and_congr (form w) Iff.rfl

omit b a in
theorem reciprocal_single
    (l : (Origin Q u ∧ Origin Q z) ∨ Projective.inverse Q e u z)
    (r : (Origin Q v ∧ Origin Q z) ∨ Projective.inverse Q e v z) : u=v := by
  obtain ⟨_,m,c,t⟩ := p.toPanel
  have nz {w} (inv : Projective.inverse Q e w z) : ¬ Origin Q z :=
    (m.factors_nonzero c t ((p.inverse_iff _ _).mp inv) (m.unit_from_reflection c)).2
  rcases l with zu|iu <;> rcases r with zv|iv
  · exact m.zero_unique zu.1 zv.1
  · exact False.elim (nz iv zu.2)
  · exact False.elim (nz iu zv.2)
  · exact m.right_cancel c t p.no_box (nz iu) ((p.inverse_iff _ _).mp iu) ((p.inverse_iff _ _).mp iv)

theorem label_forms (same : ∃ z, K x x z ∧ K y y z) :
    ∃ u v t, Projective.form Q e b x x u ∧ Projective.form Q e b y y v ∧
      Cube Q e u t ∧ Cube Q e v t := by
  obtain ⟨z,hx,hy⟩ := same
  cases b
  · obtain ⟨u,fu,t,cu,l⟩ := (a _ _ _).mp hx
    obtain ⟨v,fv,_,cv,r⟩ := (a _ _ _).mp hy
    exact ⟨u,v,t,fu,fv,cu,(reciprocal_single p r l) ▸ cv⟩
  · obtain ⟨u,fu,cu⟩ := (a _ _ _).mp hx
    obtain ⟨v,fv,cv⟩ := (a _ _ _).mp hy
    exact ⟨u,v,z,fu,fv,cu,cv⟩

#print axioms table_bridge
#print axioms label_bridge
#print axioms label_rows
#print axioms action_of_pair
#print axioms reciprocal_single
#print axioms label_forms
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
