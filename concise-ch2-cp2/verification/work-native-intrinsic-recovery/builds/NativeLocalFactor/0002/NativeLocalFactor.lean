import NativeLocalRecovery

/-! A marked solution receives exactly one surjection preserving
and reflecting incidence from any structure with the local data.
The fibres can be read off before constructing this solution. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeIncidencePlane (Origin)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
  {e f i : X} {a b c : Y}

def Covers (Q : X → X → Prop) (R : Y → Y → Prop) (u : X → Y) :=
  (∀ y, ∃ x, u x=y) ∧ ∀ x y, Q x y ↔ R (u x) (u y)

theorem Repairs.faithful (h : Repairs Q e f i) {x y : X} (hs : ∀ z, Q x z ↔ Q y z) :
    x=y := by
  obtain ⟨s,d⟩ := h.ground
  by_cases t : x=y
  · exact t
  have ho : Origin Q x := fun z hz => s x y t hs ⟨z,hz⟩
  exact (d.axis_unique (PencilMoves.zero_axis ho) (row_eq.mpr hs).symm).symm

theorem fibers (g : Repairs R a b c) {u : X → Y} (p : Covers Q R u) (x y : X) :
    u x=u y ↔ row Q x=row Q y := by
  constructor
  · intro eq
    apply row_eq.mpr
    intro z
    rw [p.2,p.2,eq]
  · intro eq
    apply g.faithful
    intro w
    obtain ⟨z,rfl⟩ := p.1 w
    exact (p.2 _ _).symm.trans ((row_eq.mp eq z).trans (p.2 _ _))

theorem row_cover (h : LocalData Q e f i) : Covers Q (RowRelation Q) (row Q) := by
  refine ⟨?_,fun x y => (h.row_incidence x y).symm⟩
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

theorem factor (h : LocalData Q e f i) (g : Repairs R a b c) {u : X → Y}
    (p : Covers Q R u) : ∃ r : Relabel (RowRelation Q) R, ∀ x, r.send (row Q x)=u x := by
  have onto := (row_cover h).1
  let pick (z) := Classical.choose (onto z)
  have eq (z) : row Q (pick z)=z := Classical.choose_spec (onto z)
  have commute (x) : u (pick (row Q x))=u x := (fibers g p _ _).mpr (eq _)
  let r : Relabel (RowRelation Q) R := {
    send := fun z => u (pick z)
    inj := fun {z w} e => (eq z).symm.trans (((fibers g p _ _).mp e).trans (eq w))
    onto := fun y => by
      obtain ⟨x,rfl⟩ := p.1 y
      exact ⟨_,commute x⟩
    respects := fun z w => by
      obtain ⟨x,rfl⟩ := onto z
      obtain ⟨y,rfl⟩ := onto w
      rw [commute,commute]
      exact (h.row_incidence x y).trans (p.2 x y) }
  exact ⟨r,commute⟩

theorem unique_cover (h : LocalData Q e f i) (g : Repairs R a b c) :
    ∃ u, Covers Q R u ∧ u e=a ∧ u f=b ∧ u i=c ∧
      (∀ x y, u x=u y ↔ ∀ z, Q x z ↔ Q y z) ∧
      ∀ v, Covers Q R v → v e=a → v f=b → v i=c → v=u := by
  obtain ⟨r,he,hf,hi,uniq⟩ := h.row_joint.rigid (repairs_joint.mp g)
  let u (x) := r.send (row Q x)
  have p : Covers Q R u := by
    refine ⟨?_,fun x y => (h.row_incidence _ _).symm.trans (r.respects _ _)⟩
    intro y
    obtain ⟨z,rfl⟩ := r.onto y
    obtain ⟨x,rfl⟩ := (row_cover h).1 z
    exact ⟨x,rfl⟩
  refine ⟨u,p,he,hf,hi,fun x y => (fibers g p x y).trans row_eq,?_⟩
  intro v pv ve vf vi
  obtain ⟨w,hw⟩ := factor h g pv
  have same := uniq w ((hw e).trans ve) ((hw f).trans vf) ((hw i).trans vi)
  exact funext fun x => (hw x).symm.trans (congrFun same _)

theorem injective_iff (h : LocalData Q e f i) (g : Repairs R a b c) {u : X → Y}
    (p : Covers Q R u) : (∀ x y, u x=u y → x=y) ↔ Repairs Q e f i := by
  constructor
  · intro inj
    exact repairs_ground.mpr ⟨fun x y ne eq _ => ne (inj x y ((fibers g p _ _).mpr
      (row_eq.mpr eq))),h⟩
  · exact fun t x y eq => t.faithful (row_eq.mp ((fibers g p x y).mp eq))

#print axioms Covers
#print axioms factor
#print axioms unique_cover
#print axioms injective_iff
end Concise.NativeIncidenceDiagram.LocalBook
