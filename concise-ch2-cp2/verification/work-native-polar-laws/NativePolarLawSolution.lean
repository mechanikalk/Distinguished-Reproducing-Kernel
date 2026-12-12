import NativePolarMarkPair
import NativePolarMembership
import NativePolarMetricDirect
import NativePolarTranslationDirect

/-! Compare two descriptions of the same solution. The relational
statements, the twenty-address support equation and the orientation
classification have a separate proof from the function-valued laws,
global metric and comparison of different carriers. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeIncidencePlane (Radial Origin Plus Times Inverse Pairing Conjugate Opposite)
variable {X Y I : Type} {Q : X → X → Prop} {e f i : X} {R : Y → Y → Prop} {a b c : Y}

theorem Three.row_equivalence (h : Three Q e f i) (x y : X) :
    SameRow Q x y ↔ ¬ x≠y := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,_,hx⟩ := p.grid.cover x
  obtain ⟨_,_,hy⟩ := p.grid.cover y
  constructor
  · intro eq
    obtain ⟨rfl,rfl⟩ := (p.row_labels r s h.no_box hx hy).mp eq
    exact p.grid_not_distinct r s h.no_box hx hy
  · exact fun n z => (h.members.2.1.observes n z).1

def DirectLaws (Q : X → X → Prop) (e f i : X) :=
  (∀ n, readings Q e f i n ↔ n<20) ∧ LocalCheck.Single extended (readings Q e f i) ∧
  FiniteReadings Q e f ∧ RadialExtensionality Q e ∧ RowRepresentation Q e f ∧
  (∀ x y, SameRow Q x y ↔ ¬ x≠y) ∧ RelationalOperators Q e f ∧ ArithmeticLaws Q e f ∧
  (∀ x, Radial Q e x → (¬ Origin Q x ↔ ∃ y, Times Q e f x y e ∧ Times Q e f y x e ∧
    ∀ w, Inverse Q e f x w ∨ Inverse Q e f w x → w=y)) ∧
  (∀ x y, Q x y ↔ Q y x) ∧
  (∀ x y z, Pairing Q e f x y z → (Q x y ↔ Opposite Q e f e z)) ∧
  (∀ x y, MetricDomain Q e f false x y ↔ ¬ Pairing Q e f x x e ∧ ¬ Pairing Q e f y y e) ∧
  (∀ s x y, MetricDomain Q e f s x y ↔ ∃ q t, Metric Q e f s x y q t) ∧
  (∀ s x y q t, Metric Q e f s x y q t →
    Conjugate Q e f q q ∧ Conjugate Q e f t t ∧ Plus Q e f q t e) ∧
  (∀ x y t, Spread Q e f true x y t → (Origin Q t ↔ Q x y)) ∧
  ∃ j m, i≠j ∧ Opposite Q e f i j ∧ Conjugate Q e f i j ∧ Opposite Q e f e m ∧
    (∀ x, Times Q e f x x m ↔ x=i ∨ x=j) ∧ (∀ x, Membership Q e f x ↔ x=i ∨ x=j)

theorem Three.direct (h : Three Q e f i) : DirectLaws Q e f i := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨j,m,ne,op,conj,neg,roots,marks⟩ := h.orientations
  obtain ⟨finite,ops,ext,rep⟩ := h.members
  refine ⟨h.twenty,single_iff_three.mpr h,finite,ext,rep,h.row_equivalence,ops,h.drawing_arithmetic,
    ?_,h.symmetric,fun _ _ _ => h.edge_pairing,h.hyperbolic_domain,p.metric_iff r s,
    fun _ _ _ _ _ => h.normalized,h.incident,j,m,ne,op,conj,neg,roots,
    fun x => membership_iff.trans (marks x)⟩
  intro x hx
  constructor
  · intro hn
    obtain ⟨y,_,_,u,v,w,_⟩ := (h.inverse x hx).mp hn
    exact ⟨y,u,v,w⟩
  · rintro ⟨_,u,_⟩
    exact (p.factors_nonzero r s u (p.unit_from_reflection r)).1

theorem direct_iff : Membership Q e f i ↔ DirectLaws Q e f i :=
  ⟨fun h => (membership_iff.mp h).direct,fun h => (twenty_iff.mp h.1).membership⟩

theorem Three.point_laws (h : Three Q e f i) : PointLaws Q e f := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨G,J,K,hp⟩ := p.direct_operators r s h.no_box
  exact ⟨G,J,K,hp,fun _ _ _ q => hp.unique q,hp.1.regular,hp.1.two_sided⟩

theorem laws (h : Membership Q e f i) :
    DirectLaws Q e f i ∧ PointLaws Q e f ∧ MetricLaws Q e f ∧ ∀ x, ¬ Q x x := by
  have g := membership_iff.mp h
  exact ⟨g.direct,g.point_laws,g.metric_laws,g.irreflexive⟩

theorem marked_unique (h : Membership Q e f i) (g : Membership R a b c) :
    ∃ u : Relabel Q R, u.send e=a ∧ u.send f=b ∧ u.send i=c ∧
      ∀ v : Relabel Q R, v.send e=a → v.send f=b → v.send i=c → v.send=u.send :=
  (membership_iff.mp h).rigidity (membership_iff.mp g)

theorem Realized.recovered {u : PointState X (Bank I)} (h : Realized Q u i) :
    Membership Q u.e u.f i ∧ DirectLaws Q u.e u.f i :=
  ⟨h.2.2.1.three.membership,h.2.2.1.three.direct⟩

/-- Isolate the use of the prior model for consistency. -/
theorem witness : ∃ (X : Type) (Q : X → X → Prop) (e f i : X), Membership Q e f i := by
  obtain ⟨X,Q,e,f,i,h⟩ := TransferBook.exists_joint
  exact ⟨X,Q,e,f,i,(repairs_joint.mpr h).three.membership⟩

#print axioms Three.row_equivalence
#print axioms DirectLaws
#print axioms Three.direct
#print axioms direct_iff
#print axioms Three.point_laws
#print axioms laws
#print axioms marked_unique
#print axioms Realized.recovered
#print axioms witness
end Concise.NativeIncidenceDiagram.LocalBook
