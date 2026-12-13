import Primitive

/-!
What changes when *all* primitive idempotents, or *all* primitive
orthogonal projections, count as points? A proper point has a nonzero
complement. That complement contains another point.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Joint
open LocalBook (Pressure)
variable {X : Type} {xs : List X} {w : Mass X} {H P R Q : Kernel X} {C : Rule X}

def complement (H P : Kernel X) : Kernel X := fun x y => H x y - P x y

structure Residual (C : Rule X) (H P R : Kernel X) : Prop where
  mem : supported C H R
  idem : C R R = R
  nz : R ≠ fun _ _ => 0
  left : C P R = (fun _ _ => 0)
  right : C R P = (fun _ _ => 0)

theorem residual (fix : product xs w H H = H)
    (hp : supported (product xs w) H P) (idem : product xs w P P = P) (ne : P ≠ H) :
    Residual (product xs w) H P (complement H P) := by
  have a : product xs w H (complement H P) = complement H P := by
    unfold complement
    rw [mul_sub_right,fix,hp.1]
  have b : product xs w (complement H P) H = complement H P := by
    unfold complement
    rw [mul_sub_left,fix,hp.2]
  have l : product xs w P (complement H P) = (fun _ _ => 0) := by
    unfold complement
    rw [mul_sub_right,hp.2,idem]
    funext x y
    exact Rat.sub_self
  refine ⟨⟨a,b⟩,?_,?_,l,?_⟩
  · change product xs w (fun x y => H x y - P x y) (complement H P) = _
    rw [mul_sub_left,a,l]
    funext x y
    grind only
  · intro zero
    apply ne
    funext x y
    have eq : H x y - P x y = 0 := congrFun (congrFun zero x) y
    grind only
  · unfold complement
    rw [mul_sub_left,hp.1,idem]
    funext x y
    exact Rat.sub_self

theorem Residual.disjoint (r : Residual (product xs w) H P R)
    (assoc : AssociativeProduct xs w) (q : Generated R Q) :
    product xs w P Q = (fun _ _ => 0) ∧ product xs w Q P = (fun _ _ => 0) := by
  obtain ⟨a,b⟩ := q.supported_by r.idem
  constructor
  · exact (congrArg (product xs w P) a.symm).trans
      ((assoc P R Q).symm.trans (by rw [r.left,mul_zero_left]))
  · exact (congrArg (fun A => product xs w A P) b.symm).trans
      ((assoc Q R P).trans (by rw [r.right,mul_zero_right]))

theorem Primitive.companion (p : Primitive (product xs w) H P) (assoc : AssociativeProduct xs w)
    (fix : product xs w H H = H) (ne : P ≠ H) :
    ∃ Q, Primitive (product xs w) H Q ∧
      product xs w P Q = (fun _ _ => 0) ∧ product xs w Q P = (fun _ _ => 0) := by
  have r := residual fix (p.mem.supported_by fix) p.idem ne
  obtain ⟨_,_,h⟩ := nonzero_entry r.nz
  obtain ⟨Q,gen,nz,idem,corner⟩ := offdiag r.idem h
  exact ⟨Q,(primitive_of_compression gen nz idem corner).lift assoc fix r.idem r.mem,
    r.disjoint assoc gen⟩

theorem Atom.companion (p : Atom (product xs w) H P) (assoc : AssociativeProduct xs w)
    (enum : Enumeration xs) (pos : ∀ x, 0 < w x) (sym : ∀ x y, H x y = H y x)
    (fix : product xs w H H = H) (ne : P ≠ H) :
    ∃ Q, Atom (product xs w) H Q ∧
      product xs w P Q = (fun _ _ => 0) ∧ product xs w Q P = (fun _ _ => 0) := by
  have r := residual fix (p.mem.supported_by fix) p.idem ne
  have rs (x y : X) : complement H P x y = complement H P y x := by
    unfold complement
    rw [sym x y,p.sym x y]
  obtain ⟨i,h⟩ := diagonal_witness enum pos rs r.idem r.nz
  have q := section_atom r.idem rs h
  exact ⟨_,⟨q.toPrimitive.lift assoc fix r.idem r.mem,q.sym⟩,r.disjoint assoc q.mem⟩

/-- If a point is the unit then the point space is a singleton. -/
theorem Primitive.unique (p : Primitive (product xs w) H P)
    (q : Primitive (product xs w) H Q) (fix : product xs w H H = H) (eq : P = H) : Q = P := by
  subst P
  obtain ⟨l,r⟩ := q.mem.supported_by fix
  exact p.minimal Q q.mem q.idem l r q.nz

abbrev IdemPoint (C : Rule X) (H : Kernel X) := {P // Primitive C H P}
def Mutual (p q : IdemPoint C H) : Prop :=
  C p.val q.val = (fun _ _ => 0) ∧ C q.val p.val = (fun _ _ => 0)

/-- An empty row would give a singleton, contradicting the fork. -/
theorem all_idempotents_fail (assoc : AssociativeProduct xs w)
    (fix : product xs w H H = H) (e f i : IdemPoint (product xs w) H) :
    ¬ Pressure Mutual e f i := by
  intro g
  obtain ⟨o,empty⟩ := g.reflection.origin
  have eq : o.val = H := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨Q,q,both⟩ := o.property.companion assoc fix ne
    exact empty ⟨Q,q⟩ both
  have one (p : IdemPoint (product xs w) H) : p = o :=
    Subtype.ext (o.property.unique p.property fix eq)
  obtain ⟨x,y,_,ne,_⟩ := g.moves.fork g.reflection
  exact ne ((one x).trans (one y).symm)

theorem all_rays_fail (assoc : AssociativeProduct xs w)
    (enum : Enumeration xs) (pos : ∀ x, 0 < w x) (sym : ∀ x y, H x y = H y x)
    (fix : product xs w H H = H) (e f i : Ray (product xs w) H) :
    ¬ Pressure Inc e f i := by
  intro g
  obtain ⟨o,empty⟩ := g.reflection.origin
  have eq : o.val = H := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨Q,q,l,_⟩ := o.property.companion assoc enum pos sym fix ne
    exact empty ⟨Q,q⟩ l
  have one (p : Ray (product xs w) H) : p = o :=
    Subtype.ext (o.property.toPrimitive.unique p.property.toPrimitive fix eq)
  obtain ⟨x,y,_,ne,_⟩ := g.moves.fork g.reflection
  exact ne ((one x).trans (one y).symm)

/-- Restricting to a chart *does* secure the empty row for its chosen origin. -/
abbrev Chart (o : Ray C H) := {p : Ray C H // ¬ Inc o p}
def chartInc {o : Ray C H} (p q : Chart o) : Prop := Inc p.val q.val
def base (o : Ray C H) : Chart o :=
  ⟨o,fun eq => o.property.nz (o.property.idem.symm.trans eq)⟩

theorem empty_in_chart (o : Ray C H) (q : Chart o) : ¬ chartInc (base o) q := q.property

#print axioms residual
#print axioms Residual.disjoint
#print axioms Primitive.companion
#print axioms Atom.companion
#print axioms Primitive.unique
#print axioms all_idempotents_fail
#print axioms all_rays_fail
#print axioms empty_in_chart
end Concise.NativeIncidenceDiagram.SymmetryTest.Joint
