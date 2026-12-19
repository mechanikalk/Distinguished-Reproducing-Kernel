import SectorSwitch

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X I J : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c m n : X}

/-- The input is the original return test. The two fixed answers, the
    disjunction for every probe, all budgets and both comparisons are
    conclusions. Recording happens only after deriving them. -/
theorem complexity_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      SectorHit L e ∧ ¬ SectorHit L o ∧
      (∀ x, SectorHit L x ↔ SectorBit Q x) ∧ (∀ x, SectorHit L x ∨ ¬ SectorHit L x) ∧
      (∀ F, SectorPoly Q e o F → ∀ n, rc_count Q e o n →
        ∃ c, F n c ∧ rc_count Q e o c ∧ ∀ d, F n d → SameRow Q c d) ∧
      (∀ (I J : Type) (R : X → (I → X) → Prop),
        SectorP Q e o L R ↔ SectorWordNP Q e o L J R) ∧
      (∃ a b c S, IntrinsicSum Q e e a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q b e c ∧
        SectorWordTest Q e o L a (SectorSwitch Q e) ∧
        SectorColumns Q e o (SectorSwitch Q e) c S ∧ (∀ y, S y) ∧
        ∀ u v, ∃ y, ¬ (SectorSwitch Q e (fun _ => e) u ↔ SectorSwitch Q e (fun _ => e) y) ∧
                    ¬ (SectorSwitch Q e (fun _ => o) v ↔ SectorSwitch Q e (fun _ => o) y)) ∧
      (∀ (I : Type) (R : X → (I → X) → Prop),
        (SectorP Q e o L R ↔ SectorNP₁ Q e o L R) ∧
        (SectorP Q e o L R ↔ SectorGraphLow Q e o L R)) ∧
      (∀ (I : Type) (V : (I → X) → X → Prop) n, SectorTest Q e o L n V →
        SectorSelect Q e o L n V) ∧
      (∀ (I : Type) (A : (I → X) → Prop),
        (¬ SectorTest Q e o L o (SectorGraph Q A)) ∧
        (∀ n, SectorFind Q e o L n A → ∀ x, ∃ y, (y = e ∨ y = o) ∧ SectorGraph Q A x y) ∧
        ∀ n m, rc_count Q e o n → IntrinsicSum Q n e m →
          (SectorFind Q e o L n A ↔ SectorTest Q e o L m (SectorGraph Q A))) ∧
      let R := fun n (x : X → X) => SectorBit Q (x n)
      SectorP Q e o L R ∧ SectorNP₁ Q e o L R ∧ SectorGraphLow Q e o L R ∧
      ∃ t, IntrinsicSum Q e e t ∧ ∀ n, SectorFind Q e o L e (R n) ∧
        ¬ SectorFind Q e o L o (R n) ∧ SectorTest Q e o L t (SectorGraph Q (R n)) ∧
        ¬ SectorTest Q e o L e (SectorGraph Q (R n))
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_,_,_,back,_,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have onBit : SectorBit Q e := ⟨e,ee⟩
  have offBit : ¬ SectorBit Q o := fun ⟨t,h⟩ => ra_origin w t h
  have readings : ∀ x, SectorBit Q x ∨ ¬ SectorBit Q x := (polar_local given).2
  -- The selected partner and the original row have the same contacts.
  have via : ∀ L : X → X → X → Prop, (∀ x y, Q x y ↔ Links L x y) →
      ∀ x, SectorHit L x ↔ SectorBit Q x := by
    intro L eq x
    exact ⟨fun ⟨t,h⟩ => ⟨t,(eq x t).mpr h⟩,fun ⟨t,h⟩ => ⟨t,(eq x t).mp h⟩⟩
  have link := via _ back
  have live := (link e).mpr onBit
  have blank := fun h => offBit ((link o).mp h)
  have read := fun x => (readings x).imp (link x).mpr (fun h t => h ((link x).mp t))
  refine ⟨live,blank,link,read,fun _ poly _ hn => sector_scale w poly hn,
    fun _ => sector_words w read,?_,fun _ => sector_classes w read link onBit offBit,
    fun _ _ _ => sector_choice read live blank,?_,sector_example w read link onBit offBit⟩
  · have total := (an_group w).reversible.toProbeSum.total
    obtain ⟨a,two⟩ := total e e
    obtain ⟨b,three⟩ := total a e
    obtain ⟨c,four⟩ := total b e
    obtain ⟨S,cols,cover⟩ := sector_switch_cover w readings onBit offBit two three four
    exact ⟨a,b,c,S,two,three,four,sector_switch_test w link two,cols,cover,
      sector_switch_escape readings onBit offBit⟩
  intro I A
  exact ⟨sector_no_free_test w onBit offBit am_refl,
    fun _ => sector_emit read onBit offBit,
    fun _ _ => sector_exact w read link onBit offBit⟩

/-- A closed instance uses the predecessor model and re-enters the
    very same theorem. No model axiom or problem family is supplied. -/
theorem complexity_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ SectorHit L e ∧ ¬ SectorHit L o ∧
      (∀ (I J : Type) (R : X → (I → X) → Prop),
        SectorP Q e o L R ↔ SectorWordNP Q e o L J R) ∧
      (∃ a b c S, IntrinsicSum Q e e a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q b e c ∧
        SectorWordTest Q e o L a (SectorSwitch Q e) ∧
        SectorColumns Q e o (SectorSwitch Q e) c S ∧ (∀ y, S y) ∧
        ∀ u v, ∃ y, ¬ (SectorSwitch Q e (fun _ => e) u ↔ SectorSwitch Q e (fun _ => e) y) ∧
                    ¬ (SectorSwitch Q e (fun _ => o) v ↔ SectorSwitch Q e (fun _ => o) y)) ∧
      (∀ (I : Type) (R : X → (I → X) → Prop),
        (SectorP Q e o L R ↔ SectorNP₁ Q e o L R) ∧
        (SectorP Q e o L R ↔ SectorGraphLow Q e o L R)) ∧
      let R := fun n (x : X → X) => SectorBit Q (x n)
      SectorP Q e o L R ∧ SectorNP₁ Q e o L R ∧ SectorGraphLow Q e o L R ∧
      ∃ t, IntrinsicSum Q e e t ∧ ∀ n, SectorFind Q e o L e (R n) ∧
        ¬ SectorFind Q e o L o (R n) ∧ SectorTest Q e o L t (SectorGraph Q (R n)) ∧
        ¬ SectorTest Q e o L e (SectorGraph Q (R n)) := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,pair,⟨yes,no,_,_,_,words,switch,classes,_,_,example'⟩,_⟩ :=
    (complexity_return (polar_recover sol ee)).2 e ee
  exact ⟨X,Q,e,o,K,L,ee,zero,pair,yes,no,words,switch,classes,example'⟩

#print axioms complexity_return
#print axioms complexity_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
