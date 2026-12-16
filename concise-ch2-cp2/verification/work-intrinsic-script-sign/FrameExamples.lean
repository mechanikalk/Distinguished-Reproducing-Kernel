import FrameSelection

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
variable {F X : Type} [Fld F] {G : X → X → F} {q : X → X} {u v x y : X} {a b c t : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {K : X → X → X → Prop} {e f o : X}

open NativeIncidencePlane (Origin Radial Same)
variable {P : X → X → Prop} {k w z : X}

open PhaseGrowth FrameBridge
open Probes (Entries)
variable {B : X → Pt F}

open NativeIncidencePlane (Plus Times)

open CycleForms SectionGlue Release
open ClaudeModel.SixPhase

theorem model_span (F : Type) [Fld F] : RowSpan (h (F:=F)) := by
  intro x y a b
  refine ⟨(a*x.1+b*y.1,a*x.2+b*y.2),?_⟩
  intro z
  fring [h]

theorem generated_turn (F : Type) [Fld F] :
    let K := Entries (compactPoint (F:=F))
    let q := fun x : Pt F => (-x.2,x.1)
    Generated h q pf pe ∧ (∀ x y, det (q x) (q y)=det x y) ∧
      (∀ x y, compactPoint (q x) (q y)=compactPoint x y ∧
        negPoint (q x) (q y)=negPoint x y) ∧
      Release.Expands K (fun x y z => K (q x) (q y) z) ∧
      (∀ x, q (q (q (q x)))=x) ∧ (∀ x, q x=x → x=po) := by
  intro K q
  have keep (x y : Pt F) := ray_tables
    (show h (q x) (q y)=h x y by dsimp only [q,h]; fring)
  have w := datum_full (ReflectionExamples.model_frame F).1.datum
  refine ⟨?_,?_,keep,Release.expands w ?_,?_,?_⟩
  · intro x y
    dsimp only [h,q,pe,pf]
    fring
  · intro x y
    dsimp only [q,det]
    fring
  · intro x y z
    change compactPoint x y=z ↔ compactPoint (q x) (q y)=z
    rw [(keep x y).1]
  · intro x
    apply pair_eq <;> dsimp only [q] <;> rw [neg_neg]
  intro x eq
  have a : -x.2=x.1 := congrArg Prod.fst eq
  have b : x.1=x.2 := congrArg Prod.snd eq
  have nz : x.2=𝟘 := mul_cancel two_ne
    (by
      rw [mul_zero,show (two : F) = 𝟙 + 𝟙 from rfl,add_mul,one_mul,←addN x.2]
      exact congrArg (fun z => x.2+z) (a.trans b).symm)
  exact pair_eq (b.trans nz) nz

theorem twist_event :
    ∃ (F : Type) (_ : Fld F),
      let K := Entries (compactPoint (F:=F))
      let q := fun x : Pt F => (-x.2,x.1)
      ReturnsAt K pe pf po ∧ RowSpan (h (F:=F)) ∧
      Generated h q pf pe ∧ (∀ x y, det (q x) (q y)=det x y) ∧
      (∀ x y, compactPoint (q x) (q y)=compactPoint x y ∧
        negPoint (q x) (q y)=negPoint x y) ∧
      Release.Expands K (fun x y z => K (q x) (q y) z) ∧
      (∀ x, q (q (q (q x)))=x) ∧ (∀ x, q x=x → x=po) ∧
      Range.Unique K ∧ Reproducing F ∧ History.Continues K pe pf po ∧
      (∀ x : Pt F, x≠po → ∃ u, Candidate compactPoint negPoint po x u) ∧
      ¬ CentreRoots K := by
  obtain ⟨D,inst,_,uniq,rep,_,cont,live,_,no,_⟩ := individual_without_reuse
  obtain ⟨gen,det,keep,expand,fourth,free⟩ := generated_turn D
  have r := (ReflectionExamples.model_frame D).1
  refine ⟨D,inst,r,model_span D,gen,det,keep,expand,fourth,free,uniq,rep,cont,live,?_⟩
  intro roots
  obtain ⟨a,sq,sk⟩ := (RankTest.model_centre D).mp roots
  exact no pe _ (recurrent_read.mpr ⟨pe_ne,a,sq,sk,rfl⟩)

theorem constructed_event :
    let F := Euclid.Complex
    let K := Entries (compactPoint (F:=F))
    let q := fun x : Pt F => (-x.2,x.1)
    ReturnsAt K pe pf po ∧ RowSpan (h (F:=F)) ∧
      Generated h q pf pe ∧ (∀ x y, det (q x) (q y)=det x y) ∧
      (∀ x y, compactPoint (q x) (q y)=compactPoint x y ∧
        negPoint (q x) (q y)=negPoint x y) ∧
      Release.Expands K (fun x y z => K (q x) (q y) z) ∧
      (∀ x, q (q (q (q x)))=x) ∧ (∀ x, q x=x → x=po) ∧
      Range.Unique K ∧ Reproducing F ∧ CentreRoots K ∧
      (∀ x : Pt F, x≠po → ∃ a b, a≠b ∧ ∀ y, Recurrent compactPoint negPoint po x y ↔ y=a ∨ y=b) := by
  obtain ⟨gen,det,keep,expand,fourth,free⟩ := generated_turn Euclid.Complex
  obtain ⟨_,uniq,rep,_,two,_⟩ := ordered_recurrence
  obtain ⟨a,sq,_,_⟩ := Euclid.phase
  exact ⟨(ReflectionExamples.model_frame Euclid.Complex).1,model_span Euclid.Complex,gen,det,keep,expand,fourth,free,
    uniq,rep,(RankTest.model_centre Euclid.Complex).mpr ⟨a,sq,forced_skew sq⟩,two⟩

#print axioms model_span
#print axioms generated_turn
#print axioms twist_event
#print axioms constructed_event
end Concise.FieldModel.EventFrame
