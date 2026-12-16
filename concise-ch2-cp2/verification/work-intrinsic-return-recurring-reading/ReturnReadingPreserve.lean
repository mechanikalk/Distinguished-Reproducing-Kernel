import ReturnOrbitContact

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- At each nonexceptional radial target, a label keeping every old
positive reading after two passes must be this target. Existence of a
keeper and reflection of negative readings are both conclusions. -/
def rg_keep (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J, sc_pair Q H J ∧ co_overlap Q D H ∧
    ∀ z, (∀ t w, Q e t → Chain J J t w → Q z w) → z=a

theorem rg_target (p : sc_pair Q H J)
    (keep : ∀ z, (∀ t w, Q e t → Chain J J t w → Q z w) → z=a) :
    Chain H H e a ∧ (∀ z, SameRow Q a z → z=a) ∧
    ∀ t w, Chain J J t w → (Q e t ↔ Q a w) := by
  have m := sc_double p
  obtain ⟨z,ez⟩ := m.1.1 e
  have za := keep z (fun _ _ et tw => (m.2.2 ez tw).mp et)
  subst z
  exact ⟨ez,fun y row => keep y (fun _ w et tw => (row w).mp ((m.2.2 ez tw).mp et)),
    fun _ _ tw => m.2.2 ez tw⟩

theorem rg_keep_axis (r : rg_keep Q e o D) :
    pj_axis Q e o ∧
    ∀ a, Radial Q e a → a=o ∨ ∃ H J, sc_pair Q H J ∧ co_overlap Q D H ∧
      ∃ x, H e x ∧ H x a := by
  constructor
  · intro a ra
    rcases r _ ra with eq|⟨H,J,p,_,k⟩
    · exact .inl eq
    obtain ⟨ea,pin,_⟩ := rg_target p k
    exact .inr ⟨⟨_,_,sc_double p,ea⟩,pin⟩
  intro a ra
  rcases r _ ra with eq|⟨H,J,p,c,k⟩
  · exact .inl eq
  exact .inr ⟨H,J,p,c,(rg_target p k).1⟩

/-- Two positive comparisons already identify the reference row. -/
theorem rg_two (g : cf_seed Q e o M) :
    ∃ u v, Q e u ∧ Q e v ∧ ∀ z, Q z u → Q z v → SameRow Q e z := by
  have ne := ex_live_e g.1 g.2.1
  obtain ⟨f,nf,q⟩ := g.2.2.2.2
  obtain ⟨u,ru,eu⟩ := (g.2.1.2.2 _ _ g.2.1.2.1).resolve_left ((cf_empty g).1 e)
  obtain ⟨b,fb⟩ := ((cf_classify g f).2).resolve_left (fun eq => nf (eq.symm ▸ (cf_empty g).1))
  obtain ⟨v,h,k⟩ := cf_four_cross g nf q u b
  have ve := (h e (.inl rfl)).mp (g.1 _ _ eu)
  have ev := g.1 _ _ ve
  have vf := (k f (.inl rfl)).mpr (g.1 _ _ fb)
  have off : ¬ Aligned Q e v := by
    rintro ⟨r,er,row⟩
    exact q r er (g.1 _ _ ((row f).mpr vf))
  have nu : ¬ Origin Q u := fun z => z e (g.1 _ _ eu)
  refine ⟨u,v,eu,ev,?_⟩
  intro z zu zv
  exact cf_four_separate g ne (fun z => z e ve) off ((cf_four_change g ne nu ⟨u,ru,fun _ => Iff.rfl⟩ e z).mp
    (rb_shift_meet g.1 eu zu)) (rb_shift_meet g.1 ev zv)

/-- Every live row has a pair of positive comparisons that distinguish
it from every other row, allowing repeated names of the same row. -/
theorem rg_two_any (g : cf_seed Q e o M) (nx : ¬ Origin Q x) :
    ∃ u v, Q x u ∧ Q x v ∧ ∀ z, Q z u → Q z v → SameRow Q x z := by
  obtain ⟨a,D,d,xa,ea⟩ := g.2.2.2.1 x
  have ne : e≠o := fun h => ex_live_e g.1 g.2.1 (h.symm ▸ (cf_empty g).1)
  have no : a≠o := fun h => nx ((d.origin xa).mpr (h.symm ▸ (cf_empty g).1))
  obtain ⟨H,J,p,ha⟩ := (ct_partner g.2.2.1 (ct_aligned ne g.2.2.1 ea)).resolve_left no
  obtain ⟨u,v,eu,ev,sep⟩ := rg_two g
  obtain ⟨i,ui⟩ := p.2.1.1 u
  obtain ⟨j,vj⟩ := p.2.1.1 v
  obtain ⟨l,li⟩ := d.right i
  obtain ⟨r,rj⟩ := d.right j
  refine ⟨l,r,(d.edge xa li).mpr ((p.2.2 ha ui).mp eu),
    (d.edge xa rj).mpr ((p.2.2 ha vj).mp ev),?_⟩
  intro z zl zr
  obtain ⟨b,zb⟩ := d.left z
  obtain ⟨c,cb⟩ := p.1.2.1 b
  exact (ir_push_row d xa zb).mpr ((ge_rows p ha cb).mp (sep c
    ((p.2.2 cb ui).mpr ((d.edge zb li).mp zl)) ((p.2.2 cb vj).mpr ((d.edge zb rj).mp zr))))

theorem rg_exact_row (g : cf_seed Q e o M) (nx : ¬ Origin Q x)
    (add : ∀ t, Q x t → Q z t) : SameRow Q x z := by
  obtain ⟨u,v,xu,xv,sep⟩ := rg_two_any g nx
  exact sep z (add u xu) (add v xv)

#print axioms rg_keep
#print axioms rg_target
#print axioms rg_keep_axis
#print axioms rg_two
#print axioms rg_two_any
#print axioms rg_exact_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
