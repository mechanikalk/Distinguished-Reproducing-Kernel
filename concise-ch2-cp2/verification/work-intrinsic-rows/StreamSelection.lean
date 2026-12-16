import StreamThermal

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionLimit
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance
variable {r s f g j l₁ l₂ : Nat → F}

open CycleForms PhaseGrowth

theorem visible_self (x : Pt F) :
    History.Visible (Entries (compactPoint (F:=F))) pe pf (compactPoint x x) x := by
  have law := (ReflectionExamples.model_frame F).1
  have key : Entries (compactPoint (F:=F)) x x (compactPoint x x) := rfl
  exact (History.visible_iff law key).mpr
    (norm_refl law.spine (norm_square_fixed law.spine (Temperature.diagonal law key).1).1)

/-- Read off each direction map from just the first coordinate of
    its value on the first mark. No sequence of witnesses is chosen. -/
theorem read_maps (d e : Pt F → Pt F)
    (checks : (∀ v w y, compact (d v) (boost w y) = boost v (compact (d w) y)) ∧
      (∀ v w y, compact (e v) (boost w y) = boost v (compact (e w) y)) ∧
      (∀ v w, compactPoint (d v) (e w) = compactPoint v w)) :
    let a := (d pe).1
    let b := (e pe).1
    a† = -a ∧ a*b = -𝟙 ∧ (∀ v, d v = sm a v) ∧ (∀ v, e v = sm b v) := by
  obtain ⟨a,b,sa,_,eq,da,eb⟩ := (paired_directions d e).mp checks
  have h : (d pe).1 = a := (congrArg Prod.fst (da pe)).trans (mul1 _)
  have k : (e pe).1 = b := (congrArg Prod.fst (eb pe)).trans (mul1 _)
  dsimp only
  rw [h,k]
  exact ⟨sa,eq,da,eb⟩

/-- For arbitrary direction maps, cofinal visibility at one fixed scale
    forces an actual single-map solution at one of the observed stages. -/
theorem thermal_selection (d e : Nat → Pt F → Pt F)
    (checks : ∀ n, (∀ v w y, compact (d n v) (boost w y) = boost v (compact (d n w) y)) ∧
      (∀ v w y, compact (e n v) (boost w y) = boost v (compact (e n w) y)) ∧
      (∀ v w, compactPoint (d n v) (e n w) = compactPoint v w))
    (join : JointTail (fun n => (d n pe).1) (fun n => (e n pe).1))
    (scale : Pt F)
    (seen : ∀ r : Nat, ∃ i, r ≤ i ∧ History.Visible (Entries (compactPoint (F:=F)))
      pe pf scale (negPoint (d i pe) (d i pe))) :
    ∃ i, (∀ v, d i v=e i v) ∧ CycleForms.Compatible (d i) ∧
      (∀ x y, compactPoint (d i x) (d i y) = compactPoint x y ∧
        negPoint (d i x) (d i y) = negPoint x y) ∧
      (∀ v w y, compact (d i v) (compact (d i w) y) = act (-𝟙) (boost v (boost w y))) := by
  have H := fun n => read_maps (d n) (e n) (checks n)
  obtain ⟨r,test⟩ := thermal_pole join (fun n => (H n).1) (fun n => (H n).2.1) scale
  obtain ⟨i,hi,v⟩ := seen r
  obtain ⟨sk,prod,da,eb⟩ := H i
  have ok := test i hi
  rw [← da pe] at ok
  have eq := ((ok.mp v).1)
  have sq := (paired_equal prod).mpr eq
  have h := (exact_iff (d i)).mpr ⟨_,sq,sk,da⟩
  refine ⟨i,?_,h,fun x y => ⟨(both_tables h x y).1,pair_eq (both_tables h x y).2 rfl⟩,
    ((products (d i)).mp h).2⟩
  intro x
  rw [da,eb,eq]

/-- This criterion quantifies over paired products, one compact table
    and one thermal observation. Its conclusion is the original
    exchange and rotation test on the compact cubic. -/
theorem thermal_reply_iff (F : Type) [Fld F] :
    Replies (𝟙 : F) ↔
    ∃ (d e : Nat → Pt F → Pt F) (scale : Pt F),
      (∀ n, (∀ v w y, compact (d n v) (boost w y) = boost v (compact (d n w) y)) ∧
        (∀ v w y, compact (e n v) (boost w y) = boost v (compact (e n w) y)) ∧
        (∀ v w, compactPoint (d n v) (e n w) = compactPoint v w)) ∧
      JointTail (fun n => (d n pe).1) (fun n => (e n pe).1) ∧
      (∀ r : Nat, ∃ i, r ≤ i ∧ History.Visible (Entries (compactPoint (F:=F)))
        pe pf scale (negPoint (d i pe) (d i pe))) := by
  constructor
  · intro h
    obtain ⟨a,sq,sk⟩ := (RankTest.model_centre F).mp ((unit_reply F).mp h)
    exact ⟨fun _ => sm a,fun _ => sm a,_,fun _ => ⟨shift sk,shift sk,preserve sq sk⟩,
      tail_const _,fun r => ⟨r,Nat.le_refl _,visible_self _⟩⟩
  rintro ⟨d,e,m,checks,h,seen⟩
  obtain ⟨i,_,good,_⟩ := thermal_selection d e checks h m seen
  obtain ⟨a,sq,sk,_⟩ := (exact_iff _).mp good
  exact (unit_reply F).mpr ((RankTest.model_centre F).mpr ⟨a,sq,sk⟩)

#print axioms visible_self
#print axioms read_maps
#print axioms thermal_selection
#print axioms thermal_reply_iff
end Concise.FieldModel.SectionLimit
