import SignedExactWhole

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidencePlane (Origin Radial)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

/-- Changing the input of a movement to a name with the same
    row preserves all its forward contacts and directions. -/
theorem hs_exact_input (ab : SameRow Q a b) (m : am_mul Q e o c a z) :
    am_mul Q e o c b z := by
  rcases m with r|⟨H,J,p,ec,az⟩
  · exact .inl r
  let A (i j : X) := ∃ k, SameRow Q i k ∧ H k j
  have old {i j} (h : H i j) : A i j := ⟨i,fun _ => Iff.rfl,h⟩
  refine .inr ⟨A,J,⟨⟨?_,?_,?_⟩,p.2.1,?_⟩,old ec,⟨a,fun t => (ab t).symm,az⟩⟩
  · intro i
    obtain ⟨j,ij⟩ := p.1.1 i
    exact ⟨j,old ij⟩
  · intro j
    obtain ⟨i,ij⟩ := p.1.2.1 j
    exact ⟨i,old ij⟩
  · rintro i j ⟨k,ik,kj⟩ t
    refine Iff.trans ?_ (p.1.2.2 kj t)
    constructor
    · rintro ⟨s,r,si⟩
      exact ⟨s,r,fun u => (si u).trans (ik u)⟩
    rintro ⟨s,r,sk⟩
    exact ⟨s,r,fun u => (sk u).trans (ik u).symm⟩
  rintro i j u v ⟨k,ik,ku⟩ jv ij
  exact p.2.2 ku jv ((ik j).mp ij)

/-- This is the exact criterion for a further relation to survive
    the same comparison, with every argument allowed to move. -/
theorem hs_exact_stable (rows : ∀ a b, am_mul Q e o c a b ↔ SameRow Q a b)
    (R : X → X → X → Prop) :
    (∀ i j k, hs_scale_table Q e o c R i j k ↔ R i j k) ↔
      ∀ i j k x y z, R i j k → SameRow Q i x → SameRow Q j y → SameRow Q k z → R x y z := by
  constructor
  · exact fun keep i j k x y z r a b d =>
      (keep x y z).mp ⟨i,j,k,r,(rows _ _).mpr a,(rows _ _).mpr b,(rows _ _).mpr d⟩
  intro closed i j k
  have fix (t) := (rows t t).mpr (fun _ => Iff.rfl)
  refine ⟨?_,fun h => ⟨i,j,k,h,fix i,fix j,fix k⟩⟩
  rintro ⟨a,b,d,h,ai,bj,dk⟩
  exact closed a b d i j k h ((rows _ _).mp ai) ((rows _ _).mp bj) ((rows _ _).mp dk)

/-- The comparison operation itself has the same return property
    on its outputs, including relations that did not start stable. -/
theorem hs_exact_twice (rows : ∀ a b, am_mul Q e o c a b ↔ SameRow Q a b)
    (R : X → X → X → Prop) :
    ∀ x y z, hs_scale_table Q e o c (hs_scale_table Q e o c R) x y z ↔
      hs_scale_table Q e o c R x y z := by
  apply (hs_exact_stable rows _).mpr
  rintro i j k x y z ⟨a,b,d,h,u,v,w⟩ ix jy kz
  exact ⟨a,b,d,h,hs_exact_alias (fun _ => Iff.rfl) ix u,
    hs_exact_alias (fun _ => Iff.rfl) jy v,hs_exact_alias (fun _ => Iff.rfl) kz w⟩

/-- Transport the internal multiplication through pointwise
    agreement. This also transports the quantified motions. -/
theorem hs_exact_rebuild {P : X → X → Prop} (eq : ∀ i j, Q i j ↔ P i j) :
    am_mul Q e o c x y → am_mul P e o c x y := by
  have row (i j) : SameRow Q i j ↔ SameRow P i j := by
    exact ⟨fun r t => (eq i t).symm.trans ((r t).trans (eq j t)),
      fun r t => (eq i t).trans ((r t).trans (eq j t).symm)⟩
  have al (i j) : Aligned Q i j ↔ Aligned P i j := by
    constructor
    · rintro ⟨k,rfl|none,r⟩
      · exact ⟨_,.inl rfl,(row _ _).mp r⟩
      exact ⟨k,.inr (fun ⟨t,it,kt⟩ => none ⟨t,(eq _ _).mpr it,(eq _ _).mpr kt⟩),(row _ _).mp r⟩
    rintro ⟨k,rfl|none,r⟩
    · exact ⟨_,.inl rfl,(row _ _).mpr r⟩
    exact ⟨k,.inr (fun ⟨t,it,kt⟩ => none ⟨t,(eq _ _).mp it,(eq _ _).mp kt⟩),(row _ _).mpr r⟩
  have line {H} (p : LineMotion Q H) : LineMotion P H :=
    ⟨p.1,p.2.1,fun {i j} h k => (al k i).symm.trans ((p.2.2 h k).trans (al k j))⟩
  rintro (⟨co,yo⟩|⟨H,J,p,ec,xy⟩)
  · exact .inl ⟨(row _ _).mp co,(row _ _).mp yo⟩
  exact .inr ⟨H,J,⟨line p.1,line p.2.1,
    fun {_ _ _ _} h j q => (eq _ _).mp (p.2.2 h j ((eq _ _).mpr q))⟩,ec,xy⟩

/-- Recover the action again from the new table. The old
    multiplication relation, subjected to precisely the same
    comparison as the kernel, gives that recovered action.
    Equality throughout is pointwise. -/
theorem hs_exact_recover (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (agree : ∀ i j z, hs_scale_table (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ G i j = z) :
    let K := fun i j t => F i j = t
    let Q := Links K
    let e := F o o
    let P := Links (fun i j t => G i j = t)
    (∀ x y, Q x y ↔ P x y) ∧
    (∀ i j k, am_mul Q e o i j k ↔ am_mul P (G o o) o i j k) ∧
    (∀ i j k, hs_scale_table Q e o c (am_mul Q e o) i j k ↔ am_mul P (G o o) o i j k) ∧
    (∀ R i j k, hs_scale_table Q e o c (hs_scale_table Q e o c R) i j k ↔
      hs_scale_table Q e o c R i j k) := by
  intro K Q e P
  obtain ⟨ce,same,_,_,_,_,_,rows,_⟩ := hs_exact_whole F G o c left right many next agree
  subst c
  have edge (i j) : KernelEdges K i j ↔ KernelEdges (fun x y t => G x y = t) i j :=
    ⟨fun ⟨t,w,h,r⟩ => ⟨t,w,(same i j).trans h,fun k => (same t k).trans (r k)⟩,
     fun ⟨t,w,h,r⟩ => ⟨t,w,(same i j).symm.trans h,fun k => (same t k).symm.trans (r k)⟩⟩
  have contact (i j) : Q i j ↔ P i j := by
    constructor
    · exact fun h => h.elim (fun r => .inl ((edge i j).mp r)) (fun r => .inr ((edge j i).mp r))
    exact fun h => h.elim (fun r => .inl ((edge i j).mpr r)) (fun r => .inr ((edge j i).mpr r))
  have mul (i j k) : am_mul Q e o i j k ↔ am_mul P (G o o) o i j k := by
    have go (t) (te : t = e) : am_mul Q e o i j k ↔ am_mul P t o i j k := by
      cases te
      exact ⟨hs_exact_rebuild contact,hs_exact_rebuild (fun x y => (contact x y).symm)⟩
    exact go _ next
  have back := (hs_exact_stable rows (am_mul Q e o)).mpr
    (fun _ _ _ _ _ _ m ix jy kz => hs_exact_alias ix kz (hs_exact_input jy m))
  exact ⟨contact,mul,fun i j k => (back i j k).trans (mul i j k),hs_exact_twice rows⟩

/-- With answer-only comparison the remaining issue can be
    read as one proposition of the recovered multiplication table.
    Does rescaling that table introduce the false answer o · e = e? -/
theorem hs_exact_probe (zero : Origin Q o) (live : ¬ Origin Q e) :
    (¬ am_mul Q e o o e e) ∧
    ((hs_rescale Q e o e (am_mul Q e o) o e e ↔ am_mul Q e o o e e) ↔
      ¬ ∀ t, Aligned Q e t) := by
  have oe : am_mul Q e o o e o := .inl ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  have right := hs_exact_right (y := e) live oe
  have no : ¬ am_mul Q e o o e e :=
    fun m => live (fun t h => zero t ((right.mp m t).mpr h))
  refine ⟨no,⟨fun agree flat => no (agree.mp ⟨o,oe,(hs_exact_collapse zero).mpr flat⟩),?_⟩⟩
  intro off
  refine ⟨?_,hs_exact_retain⟩
  rintro ⟨t,h,m⟩
  have ot := (hs_exact_right live oe).mp h
  exact (off ((hs_exact_collapse zero).mp (hs_exact_input (fun i => (ot i).symm) m))).elim

/-- Apply the one-cell test at the actual returning coefficient
    of an answer-only comparison. Both directions are constructive. -/
theorem hs_exact_probe_iff (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (agree : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ G i j = z) :
    let Q := Links (fun i j t => F i j = t)
    let e := F o o
    let M := am_mul Q e o
    (¬ M o e e) ∧ ((hs_rescale Q e o c M o e e ↔ M o e e) ↔
      ¬ ∀ t, Aligned Q e t) := by
  intro Q e M
  obtain ⟨ce,_,zero,live,_⟩ := hs_exact_directions F G left right many next agree
  subst c
  exact hs_exact_probe zero live

#print axioms hs_exact_input
#print axioms hs_exact_stable
#print axioms hs_exact_twice
#print axioms hs_exact_rebuild
#print axioms hs_exact_recover
#print axioms hs_exact_probe
#print axioms hs_exact_probe_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
