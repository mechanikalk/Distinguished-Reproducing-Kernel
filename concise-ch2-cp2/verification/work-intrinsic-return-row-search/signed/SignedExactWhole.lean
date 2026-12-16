import SignedExactGraph
import SignedExactIntrinsic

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

/-- Rescale all three names in a comparison by the same coefficient.
    The witnesses for the three multiplications need not be chosen
    together. This is the direct image of a relation, pointwise. -/
def hs_scale_table (Q : X → X → Prop) (e o c : X) (K : X → X → X → Prop)
    (x y z : X) : Prop :=
  ∃ i j k, K i j k ∧ am_mul Q e o c i x ∧ am_mul Q e o c j y ∧ am_mul Q e o c k z

theorem hs_exact_id (Q : X → X → Prop) : pmv_pair Q Eq Eq := by
  have line : LineMotion Q Eq :=
    ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩
  exact ⟨line,line,by rintro _ _ _ _ rfl rfl h; exact h⟩

theorem hs_exact_name (h : SameRow Q x y) : am_mul Q e o e x y :=
  hs_exact_alias (fun _ => Iff.rfl) h (.inr ⟨Eq,Eq,hs_exact_id Q,rfl,rfl⟩)

/-- The incidence row of the old two-sided constant entry is
    either empty or contains every name, in implication form. -/
theorem hs_exact_anchor (F : X → X → X) (left : ∀ y, F o y = e)
    (right : ∀ i, F i o = e) :
    let Q := Links (fun i j k => F i j = k)
    ∀ i j, Q o i → Q o j := by
  intro Q i j
  rintro (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
  · exact .inl ⟨z,w,(left j).trans ((left i).symm.trans h),r⟩
  exact .inl ⟨z,w,(left j).trans ((right i).symm.trans h),r⟩

/-- Enlarge one motion by o ↦ o. There is no requirement that
    the given motion already return the index of the constant row. -/
theorem hs_exact_add_origin {H J : X → X → Prop} (p : pmv_pair Q H J)
    (anchor : ∀ i j, Q o i → Q o j) :
    pmv_pair Q (fun i j => H i j ∨ (i = o ∧ j = o)) J := by
  refine ⟨⟨?_,?_,?_⟩,p.2.1,?_⟩
  · intro i
    obtain ⟨j,h⟩ := p.1.1 i
    exact ⟨j,.inl h⟩
  · intro j
    obtain ⟨i,h⟩ := p.1.2.1 j
    exact ⟨i,.inl h⟩
  · rintro i j (h|⟨rfl,rfl⟩) k
    · exact p.1.2.2 h k
    exact Iff.rfl
  rintro i j u v (h|⟨rfl,rfl⟩) jv hit
  · exact p.2.2 h jv hit
  exact anchor j v hit

theorem hs_exact_anchor_scale (anchor : ∀ i j, Q o i → Q o j)
    (hit : am_mul Q e o c a b) : am_mul Q e o c o o := by
  rcases hit with ⟨co,_⟩|⟨H,J,p,ec,_⟩
  · exact .inl ⟨co,fun _ => Iff.rfl⟩
  exact .inr ⟨_,J,hs_exact_add_origin p anchor,.inl ec,.inr ⟨rfl,rfl⟩⟩

/-- A unit comparison on all names acts as equality on the
    contact rows. This is the left unit law on every name, even
    one which never appears as an answer. -/
theorem hs_exact_unit_rows (F : X → X → X)
    (keep : ∀ i j k, hs_scale_table (Links (fun x y t => F x y = t)) e o e
      (fun x y t => F x y = t) i j k → F i j = k) :
    let Q := Links (fun i j k => F i j = k)
    ∀ a b, am_mul Q e o e a b ↔ SameRow Q a b := by
  intro Q a b
  refine ⟨?_,hs_exact_name⟩
  intro ab
  have idm (t : X) : am_mul Q e o e t t := hs_exact_name (fun _ => Iff.rfl)
  intro i
  have ai : F b i = F a i := keep b i _ ⟨a,i,F a i,rfl,ab,idm i,idm _⟩
  have ia : F i b = F i a := keep i b _ ⟨i,a,F i a,rfl,idm i,ab,idm _⟩
  constructor
  · rintro (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
    · exact .inl ⟨z,w,ai.trans h,r⟩
    exact .inr ⟨z,w,ia.trans h,r⟩
  rintro (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
  · exact .inl ⟨z,w,ai.symm.trans h,r⟩
  exact .inr ⟨z,w,ia.symm.trans h,r⟩

/-- A coefficient that acts anywhere has its stated value on
    the right unit, uniquely up to names with the same row. -/
theorem hs_exact_right (live : ¬ Origin Q e) (hit : am_mul Q e o c a b) :
    am_mul Q e o c e y ↔ SameRow Q c y := by
  refine ⟨?_,fun row => hs_exact_alias (fun _ => Iff.rfl) row (hs_exact_factor hit)⟩
  rintro (⟨co,yo⟩|⟨H,J,p,ec,ey⟩)
  · exact fun k => (co k).trans (yo k).symm
  have al : Aligned Q c y := (p.1.2.2 ey c).mp
    ((p.1.2.2 ec c).mpr ⟨c,.inl rfl,fun _ => Iff.rfl⟩)
  obtain ⟨u,rfl|none,r⟩ := al
  · exact r
  apply False.elim
  apply live
  intro t et
  obtain ⟨v,tv⟩ := p.2.1.1 t
  exact none ⟨v,p.2.2 ec tv et,(r v).mpr (p.2.2 ey tv et)⟩

/-- Compare the complete ternary graphs of two functions. The
    returned graph has the old unit at the old intersection.
    Neither placements, symmetry of answers nor a zero reading
    is needed. There is no prescribed value of F e e. -/
theorem hs_exact_whole (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (agree : ∀ i j z, hs_scale_table (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ G i j = z) :
    let K := fun i j t => F i j = t
    let Q := Links K
    let e := F o o
    c = e ∧ (∀ i j, G i j = F i j) ∧
    (∀ d, (∀ i j z, hs_scale_table Q e o d K i j z ↔ K i j z) ↔ d = e) ∧
    (∀ d, (∀ i j z, hs_rescale Q e o d K i j z ↔ K i j z) ↔ d = e) ∧
    Origin Q o ∧ (¬ Origin Q e) ∧ (¬ ∀ t, Aligned Q e t) ∧
    (∀ a b, am_mul Q e o e a b ↔ SameRow Q a b) ∧
    (∀ d a b, am_mul Q e o d a b → ∀ y, am_mul Q e o d e y ↔ SameRow Q d y) := by
  intro K Q e
  have force (U : X → X → X) (d : X) (read : U o o = e)
      (h : ∀ i j z, hs_scale_table Q e o d K i j z ↔ U i j = z) : d = e := by
    obtain ⟨_,_,_,_,act,_,_⟩ := (h o o e).mpr read
    have oo := hs_exact_anchor_scale (hs_exact_anchor F left right) act
    exact ((h o o d).mp ⟨o,o,e,rfl,oo,oo,hs_exact_factor act⟩).symm.trans read
  have ce := force G c next agree
  subst c
  have idm (t : X) : am_mul Q e o e t t := hs_exact_name (fun _ => Iff.rfl)
  have same (i j : X) : G i j = F i j :=
    (agree i j _).mp ⟨i,j,F i j,rfl,idm i,idm j,idm _⟩
  have keep (i j z : X) : hs_scale_table Q e o e K i j z → F i j = z :=
    fun h => (same i j).symm.trans ((agree i j z).mp h)
  have law : ∀ i j z, hs_rescale Q e o e K i j z ↔ K i j z := by
    intro i j z
    refine ⟨?_,hs_exact_retain⟩
    rintro ⟨t,old,m⟩
    exact keep i j z ⟨i,j,t,old,idm i,idm j,m⟩
  obtain ⟨_,_,zero,live,_⟩ := hs_exact_directions F F left right many rfl law
  have rows := hs_exact_unit_rows F keep
  refine ⟨rfl,same,?_,hs_exact_function F left ⟨e,law⟩,zero,live,?_,rows,
    fun _ _ _ hit _ => hs_exact_right live hit⟩
  · intro d
    refine ⟨force F d rfl,?_⟩
    rintro rfl i j z
    exact ⟨keep i j z,fun h => ⟨i,j,z,h,idm i,idm j,idm z⟩⟩
  intro flat
  have oe := (rows o e).mp ((hs_exact_collapse zero).mpr flat)
  exact live (fun t h => zero t ((oe t).mpr h))

#print axioms hs_scale_table
#print axioms hs_exact_id
#print axioms hs_exact_name
#print axioms hs_exact_anchor
#print axioms hs_exact_add_origin
#print axioms hs_exact_anchor_scale
#print axioms hs_exact_unit_rows
#print axioms hs_exact_right
#print axioms hs_exact_whole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
