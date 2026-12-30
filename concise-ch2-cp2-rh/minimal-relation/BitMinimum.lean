import RHPolarSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q : X → X → Prop}

/-- No single unary predicate of the rows can force every permutation
    preserving that predicate to preserve contact. A bridge for row
    equality describes a permutation on rows, allowing repeated names. -/
def bit_minimum (Q : X → X → Prop) : Prop :=
  ¬ ∃ P : X → Prop, (∀ x y, SameRow Q x y → (P x ↔ P y)) ∧
    ∀ H : X → X → Prop, Bridge (SameRow Q) (SameRow Q) H →
      (∀ x y, H x y → (P x ↔ P y)) → Bridge Q Q H

/-- Test equality of two rows by testing whether their difference is blank. -/
theorem bit_row_test {e o f : X} {M D P : X → X → Prop} (w : rw_marked Q e o f M D P)
    (x y : X) : SameRow Q x y ∨ ¬ SameRow Q x y := by
  have g := an_group w
  obtain ⟨b,xb⟩ := g.reversible.onto x y
  have xo := (g.reversible.toProbeSum.zero g.origin x).2
  rcases ro_cases w b with bo|nb
  · exact .inl (g.single xo ((ag_rows w am_refl bo am_refl).mp xb))
  exact .inr (fun r => nb (g.cancel xb xo (am_rev r)))

/-- Transpose the classes of a and b. Only row equality is decided.
    The predicate itself need not be decidable. -/
theorem bit_transpose (test : ∀ x y, SameRow Q x y ∨ ¬ SameRow Q x y)
    {P : X → Prop} (onRows : ∀ x y, SameRow Q x y → (P x ↔ P y))
    {a b : X} (ab : P a ↔ P b) :
    ∃ H, Bridge (SameRow Q) (SameRow Q) H ∧ (∀ x y, H x y → (P x ↔ P y)) ∧ H a b := by
  let H (x y : X) := (SameRow Q x a ∧ SameRow Q y b) ∨
    (SameRow Q x b ∧ SameRow Q y a) ∨
    (SameRow Q x y ∧ ¬ SameRow Q x a ∧ ¬ SameRow Q x b)
  have total : ∀ x, ∃ y, H x y := by
    intro x
    rcases test x a with xa|xa
    · exact ⟨b,.inl ⟨xa,am_refl⟩⟩
    rcases test x b with xb|xb
    · exact ⟨a,.inr (.inl ⟨xb,am_refl⟩)⟩
    exact ⟨x,.inr (.inr ⟨am_refl,xa,xb⟩)⟩
  have back : ∀ {x y}, H x y → H y x := by
    rintro x y (⟨xa,yb⟩|⟨xb,ya⟩|⟨xy,xa,xb⟩)
    · exact .inr (.inl ⟨yb,xa⟩)
    · exact .inl ⟨ya,xb⟩
    exact .inr (.inr ⟨am_rev xy,fun ya => xa (am_trans xy ya),fun yb => xb (am_trans xy yb)⟩)
  have keep : ∀ {x y u v}, H x u → H y v → SameRow Q x y → SameRow Q u v := by
    intro x y u v hx hy xy
    rcases hx with ⟨xa,ub⟩|⟨xb,ua⟩|⟨xu,xa,xb⟩ <;>
      rcases hy with ⟨ya,vb⟩|⟨yb,va⟩|⟨yv,ya,yb⟩
    · exact am_trans ub (am_rev vb)
    · have ba := am_trans (am_rev yb) (am_trans (am_rev xy) xa)
      exact am_trans ub (am_trans ba (am_rev va))
    · exact (ya (am_trans (am_rev xy) xa)).elim
    · have ab' := am_trans (am_rev ya) (am_trans (am_rev xy) xb)
      exact am_trans ua (am_trans ab' (am_rev vb))
    · exact am_trans ua (am_rev va)
    · exact (yb (am_trans (am_rev xy) xb)).elim
    · exact (xa (am_trans xy ya)).elim
    · exact (xb (am_trans xy yb)).elim
    exact am_trans (am_rev xu) (am_trans xy yv)
  refine ⟨H,⟨total,?_,?_⟩,?_,.inl ⟨am_refl,am_refl⟩⟩
  · intro y
    obtain ⟨x,yx⟩ := total y
    exact ⟨x,back yx⟩
  · intro x y u v hx hy
    exact ⟨keep hx hy,keep (back hx) (back hy)⟩
  rintro x y (⟨xa,yb⟩|⟨xb,ya⟩|⟨xy,_,_⟩)
  · exact (onRows x a xa).trans (ab.trans (onRows y b yb).symm)
  · exact (onRows x b xb).trans (ab.symm.trans (onRows y a ya).symm)
  exact onRows x y xy

/-- A blank, a self-contact and a live row without self-contact are
    distinguished by the table itself. A unary observation cannot give
    all three distinct truth values, even intuitionistically. -/
theorem bit_min {e : X} {K L : X → X → X → Prop}
    (sol : rax_solution Q e K L) (ee : Q e e) : bit_minimum Q := by
  obtain ⟨o,f,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have g := an_group w
  obtain ⟨k,ef⟩ := g.reversible.toProbeSum.total e f
  obtain ⟨t,two⟩ := g.reversible.toProbeSum.total e e
  have ke := (ap_contact (ap_coordinates w ef am_one_left am_unit).1).mpr ee
  have kk : ¬ Q k k := by
    intro hit
    have diag := ap_formula w ef am_one_left ef am_one_left am_star_one am_star_one
      am_one_left am_one_left two
    have same := (frame_direction.mpr diag.1).resolve_right
      (fun bad => bad ⟨e,ee,(ap_contact diag).mp hit⟩)
    exact am_one_live w (g.cancel two (g.reversible.toProbeSum.zero g.origin e).2 same)
  rintro ⟨P,onRows,stable⟩
  have move : ∀ a b, (P a ↔ P b) → ∃ H, Bridge Q Q H ∧ H a b := by
    intro a b same
    obtain ⟨H,d,keep,h⟩ := bit_transpose (bit_row_test w) onRows same
    exact ⟨H,stable H d keep,h⟩
  have eo : ¬ (P e ↔ P o) := by
    intro same
    obtain ⟨_,d,h⟩ := move e o same
    exact g.origin o ((d.edge h h).mp ee)
  have ek : ¬ (P e ↔ P k) := by
    intro same
    obtain ⟨_,d,h⟩ := move e k same
    exact kk ((d.edge h h).mp ee)
  have ko : ¬ (P k ↔ P o) := by
    intro same
    obtain ⟨_,d,h⟩ := move k o same
    obtain ⟨u,eu⟩ := d.left e
    exact g.origin u ((d.edge h eu).mp ke)
  have ne : ¬ P e := by
    intro pe
    exact ko ⟨fun pk => (ek ⟨fun _ => pk,fun _ => pe⟩).elim,
      fun po => (eo ⟨fun _ => po,fun _ => pe⟩).elim⟩
  have no : ¬ P o := by
    intro po
    exact ek ⟨fun pe => (ne pe).elim,fun pk => (ko ⟨fun _ => po,fun _ => pk⟩).elim⟩
  exact eo ⟨fun pe => (ne pe).elim,fun po => (no po).elim⟩

#print axioms bit_minimum
#print axioms bit_row_test
#print axioms bit_transpose
#print axioms bit_min
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
