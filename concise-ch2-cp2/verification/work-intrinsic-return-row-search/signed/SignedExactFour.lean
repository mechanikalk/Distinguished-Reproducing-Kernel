import SignedExactGraph
import SignedExactPlacement
import SignedExactCoherent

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

/-- A two-sided constant entry and exact return on the answers
    alone do not exclude universal alignment with the unit. The
    failure is witnessed by a single motion of a single triple. -/
theorem hs_exact_four :
    ∃ (F : (Bool × Bool) → (Bool × Bool) → (Bool × Bool)) (o e : Bool × Bool),
      let K := fun x y z => F x y = z
      let Q := Links K
      o ≠ e ∧ (∀ y, F o y = e) ∧ (∀ x, F x o = e) ∧ (∀ x y, F x y ≠ o) ∧
      (∀ d, (∀ x y z, hs_rescale Q e o d K x y z ↔ K x y z) ↔ d = e) ∧
      (∀ x, Aligned Q e x) ∧ (¬ hs_rectangle Q e) ∧
      (∃ H, pmv_pair Q H Eq ∧ H e e ∧ H o e ∧ H (F o e) e ∧ F e e ≠ e) ∧
      hs_scale_table Q e o e K e e e ∧ ¬ K e e e := by
  let o := (false,false)
  let e := (false,true)
  let u := (true,false)
  let z := (true,true)
  let F (i j : Bool × Bool) := bif i.1 then (bif i.2 then e else (bif j.1 then z else e))
    else (bif i.2 && (!j.1) && j.2 then z else e)
  let K := fun x y t => F x y = t
  let Q := Links K
  have oe : o ≠ e := fun h => Bool.noConfusion (show false = true from congrArg Prod.snd h)
  have ez : e ≠ z := fun h => Bool.noConfusion (show false = true from congrArg Prod.fst h)
  have oz : o ≠ z := fun h => Bool.noConfusion (show false = true from congrArg Prod.fst h)
  have left (y) : F o y = e := rfl
  have right : ∀ x, F x o = e := by rintro ⟨i,j⟩; cases i <;> cases j <;> rfl
  have casesAll (x : Bool × Bool) : x = o ∨ x = e ∨ x = u ∨ x = z := by
    rcases x with ⟨i,j⟩
    cases i <;> cases j
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    exact .inr (.inr (.inr rfl))
  have two : ∀ x y, F x y = e ∨ F x y = z := by
    rintro ⟨i,j⟩ ⟨a,b⟩
    cases i <;> cases j <;> cases a <;> cases b <;> first | exact .inl rfl | exact .inr rfl
  have no (x y) : F x y ≠ o := fun h =>
    (two x y).elim (fun r => oe (h.symm.trans r)) (fun r => oz (h.symm.trans r))
  have noEdge {x y} (h : F x y = e) : ¬ KernelEdges K x y := by
    rintro ⟨t,w,r,row⟩
    have et : e = t := h.symm.trans r
    cases et
    exact ez ((row o).trans (row e).symm)
  have only (t) (h : Q e t) : t = e := by
    rcases casesAll t with r|r|r|r
    · cases r; exact (h.elim (noEdge rfl) (noEdge rfl)).elim
    · exact r
    · cases r; exact (h.elim (noEdge rfl) (noEdge rfl)).elim
    cases r; exact (h.elim (noEdge rfl) (noEdge rfl)).elim
  have zero : Origin Q o := hs_exact_blank F left right (fun h => ez h.symm)
  have loop : Q e e := .inl ⟨z,e,rfl,fun _ => rfl⟩
  have uz : Q u z := .inl ⟨z,e,rfl,fun _ => rfl⟩
  have zu : Q z u := .inr ⟨z,e,rfl,fun _ => rfl⟩
  have uu : Q u u := .inl ⟨z,e,rfl,fun _ => rfl⟩
  have un : ¬ Q u e := fun h => h.elim (noEdge rfl) (noEdge rfl)
  have zn : ¬ Q z e := fun h => h.elim (noEdge rfl) (noEdge rfl)
  have zz : ¬ Q z z := fun h => h.elim (noEdge rfl) (noEdge rfl)
  have al {t} (miss : ¬ Q t e) : Aligned Q e t := by
    refine ⟨t,.inr ?_,fun _ => Iff.rfl⟩
    rintro ⟨v,ev,tv⟩
    exact miss (only v ev ▸ tv)
  have flat (t) : Aligned Q e t := by
    rcases casesAll t with r|r|r|r <;> cases r
    · exact al (zero _)
    · exact ⟨_,.inl rfl,fun _ => Iff.rfl⟩
    · exact al un
    exact al zn
  have off : ¬ Aligned Q u z := by
    rintro ⟨k,rfl|none,r⟩
    · exact zz ((r z).mp uz)
    exact none ⟨u,uu,(r u).mpr zu⟩
  have fixed (t) (n : ¬ Aligned Q u t) : t = z := by
    rcases casesAll t with r|r|r|r
    · cases r
      exact (n ⟨o,.inr (fun ⟨v,_,ov⟩ => zero v ov),fun _ => Iff.rfl⟩).elim
    · cases r; exact (n (hs_exact_flip (flat u))).elim
    · cases r; exact (n ⟨u,.inl rfl,fun _ => Iff.rfl⟩).elim
    exact r
  have same : ∀ x y t, hs_rescale Q e o e K x y t ↔ K x y t := by
    intro x y t
    refine ⟨?_,hs_exact_retain⟩
    rintro ⟨s,h,⟨eo,_⟩|⟨H,J,p,ee,st⟩⟩
    · exact (zero _ ((eo e).mp loop)).elim
    rcases two x y with r|r
    · have se : s = e := h.symm.trans r
      have et : H e t := se ▸ st
      obtain ⟨v,ev⟩ := p.2.1.1 e
      have ve := only v (p.2.2 ee ev loop)
      have te : Q t e := ve ▸ p.2.2 et ev loop
      exact r.trans (only t (te.elim Or.inr Or.inl)).symm
    have sz : s = z := h.symm.trans r
    have zt : H z t := sz ▸ st
    exact r.trans (fixed t (fun a => off ((p.1.2.2 zt u).mpr a))).symm
  have trial := (hs_exact_trial zero).mp flat
  have bad : F e e ≠ e := fun h => ez h.symm
  have move : am_mul Q e o e o e := (hs_exact_collapse zero).mpr flat
  have one : am_mul Q e o e e e := hs_exact_name (fun _ => Iff.rfl)
  refine ⟨F,o,e,oe,left,right,no,hs_exact_function F left ⟨e,same⟩,flat,?_,
    ⟨_,trial,.inl rfl,.inr ⟨rfl,rfl⟩,.inl rfl,bad⟩,⟨o,e,e,rfl,move,one,one⟩,bad⟩
  intro joint
  have fail := hs_exact_placement F F o e left right (fun h => oe (h o)) rfl same joint
  exact fail.2.2.2.2 flat

#print axioms hs_exact_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
