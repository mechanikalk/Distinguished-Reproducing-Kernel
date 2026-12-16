import ReturnPaired

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


variable {F : X → X → X}

/- Agreement transports the *proof* of the source. No function
   extensionality, equality of tables, or choice of new marks is used. -/
theorem source_on_agreement (r : ReturnsAt K e f o) (eq : Agree K L) :
    OrbitSource L e f o := by
  obtain ⟨d,val⟩ := dual_tests_datum.mp r.datum
  have h := eq.edges
  have data : Datum L e f o := dual_tests_datum.mpr
    ⟨move_tests d h,fun x y z => (eq x y z).symm.trans
      ((val x y z).trans (h.dual e true x y z))⟩
  exact (datum_returns_at data).source

/- In the bare ternary relation, just one output can be used as an
   input again. Even the two orientations can differ. -/
theorem reuse_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U) :
    let K := Entries F
    let S := Redo K e U
    (∃ x y z a b, S x y z ∧ (S z a b ∨ S a z b)) ↔ Agree K S := by
  intro K S
  constructor
  · rintro ⟨x,y,z,a,b,v,reuse⟩
    apply back_on_hit r cp read
    rcases nonzero_input r.spine z with zero|live
    · have h := no_new_entries F r ((copy_two F r).mp ⟨t,cp⟩) read v
      have link := (zero_cell F r x y).mp (h.trans (r.spine.pin zero))
      exact redo_hit r v (.inl (fun zx => zx y link))
    rcases reuse with h|h
    · exact redo_hit r h (.inl live)
    exact redo_hit r h (.inr live)
  intro eq
  have v := (eq o e e).mp (r.1.1 e)
  exact ⟨o,e,e,o,e,v,.inr v⟩

theorem repeat_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U) :
    let K := Entries F
    let S := Redo K e U
    (∃ x y, S x y y) ↔ Agree K S :=
  ⟨fun ⟨x,y,v⟩ => (reuse_iff F r cp read).mp ⟨x,y,y,x,y,v,.inr v⟩,
   fun eq => ⟨o,e,(eq o e e).mp (r.1.1 e)⟩⟩

/- This test does not mention an orbit source or any gate. A single
   comparison between readings of false and true is enough.
   Its label need not be prescribed. -/
theorem bit_contact_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U) :
    let K := Entries F
    let S := Redo K e U
    (∃ x y z, ReadsBit S False x ∧ ReadsBit S True y ∧ S x y z) ↔ Agree K S := by
  intro K S
  constructor
  · rintro ⟨x,y,z,h,w,v⟩
    exact (Survival.full_iff F r cp read).mpr
      ⟨x,y,z,fun eq => h.2.mpr (eq.symm ▸ w.2.mp True.intro),v⟩
  intro eq
  have src := source_on_agreement r eq
  have p := src.site.2.2
  have one := (src.unit_only e).mpr rfl
  have zero : ¬AtUnit S o := fun b => p.unit (((src.unit_only o).mp b) ▸ p.origin)
  exact ⟨o,e,e,⟨.inl p.origin,⟨False.elim,zero⟩⟩,
    ⟨.inr one,⟨fun _ => one,fun _ => True.intro⟩⟩,src.site.1.1 e⟩

/- TableNegation itself quantifies over a source. The two preceding
   criteria strip this requirement from the input. -/
theorem negation_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U) :
    let K := Entries F
    let S := Redo K e U
    (∃ x y, TableNegation S x y) ↔ Agree K S := by
  intro K S
  constructor
  · rintro ⟨_,_,a,_,c,src,_⟩
    exact (repeat_iff F r cp read).mp ⟨c,a,src.site.1.1 a⟩
  intro eq
  have src := source_on_agreement r eq
  obtain ⟨x,hx⟩ := (src.readable True).mpr (.inl True.intro)
  obtain ⟨y,hy⟩ := (src.readable (¬ True)).mpr (.inr (fun n => n True.intro))
  exact ⟨x,y,(src.read_negation hx y).mpr hy⟩

theorem logic_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U) :
    let K := Entries F
    let S := Redo K e U
    PointLogic S ↔ Agree K S := by
  intro K S
  constructor
  · intro logic
    obtain ⟨x,hx⟩ := (logic.2.1 True).mpr (.inl True.intro)
    obtain ⟨y,hy⟩ := (logic.2.1 (¬ True)).mpr (.inr (fun n => n True.intro))
    have gate := ((logic.2.2.2.2 True True x x hx hx).2 y).1.mpr hy
    exact (negation_iff F r cp read).mp ⟨x,y,gate⟩
  exact fun eq => (source_on_agreement r eq).point_logic

#print axioms source_on_agreement
#print axioms reuse_iff
#print axioms repeat_iff
#print axioms bit_contact_iff
#print axioms negation_iff
#print axioms logic_iff

end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
