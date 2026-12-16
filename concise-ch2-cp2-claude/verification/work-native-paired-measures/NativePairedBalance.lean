import NativeTotalBook

/-! Two signs from one incidence drawing. The value graphs carry no trial, chosen frame or stopping test. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y z q t u v : X}

def PositiveEntry (K : X → X → X → Prop) (e o x y z : X) :=
  ∃ a, SymmetryPairing K e x y a ∧ DrawAdd (Links K) e o e a z

def NegativeEntry (K : X → X → X → Prop) (e o x y z : X) :=
  ∃ a, SymmetryPairing K e x y a ∧ DrawAdd (Links K) e o a z e

def PairedBalance (K : X → X → X → Prop) (e o : X) (H : X → X → X → Prop) (x y q t : X) :=
  ∃ u v a b d c, H x x u ∧ H y y v ∧ H x y a ∧ H y x b ∧
    SymmetryProduct K e o u v d ∧ ¬ Origin (Links K) d ∧
    SymmetryProduct K e o a b c ∧ SymmetryProduct K e o t d c ∧ DrawAdd (Links K) e o t q e

def PositiveValues (K : X → X → X → Prop) (x y q t : X) :=
  ∃ o e, ConstantRow K o e ∧ PairedBalance K e o (PositiveEntry K e o) x y q t

def NegativeValues (K : X → X → X → Prop) (x y q t : X) :=
  ∃ o e, ConstantRow K o e ∧ PairedBalance K e o (NegativeEntry K e o) x y q t

def ValueGraph (V : X → X → X → X → Prop) (L : X → X → X → Prop) :=
  Agree L (fun x y t => ∃ q, V x y q t) ∨ Agree L (fun x y q => ∃ t, V x y q t)

variable (d : Datum K e f o)
include d

theorem positive_entry : Agree (PositiveEntry K e o) (Projective.form (Links K) e true) :=
  let p := (links_tests d).1.geometry.spine
  fun x y z => exists_congr fun a => and_congr
    (axis_pairing p (datum_axis_orbit d) x y a) (drawn_add p e a z)

theorem negative_entry : Agree (NegativeEntry K e o) (Projective.form (Links K) e false) :=
  let p := (links_tests d).1.geometry.spine
  fun x y z => exists_congr fun a => and_congr
    (axis_pairing p (datum_axis_orbit d) x y a) (drawn_add p a z e)

theorem paired_balance {s : Bool} (entries : Agree A (Projective.form (Links K) e s)) (x y q t : X) :
    PairedBalance K e o A x y q t ↔ Projective.metric (Links K) e s x y q t := by
  have g := (links_tests d).1.geometry
  have p := g.spine
  have mul (u v z : X) : SymmetryProduct K e o u v z ↔ CentreMul (Links K) e f o u v z :=
    (axis_product p (datum_axis_orbit d) u v z).trans
      ((p.incidence.projective_times p.moves u v z).symm.trans (centre_mul p u v z).symm)
  refine Iff.trans ?_ (read_gram p g.anchor entries x y q t)
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr (mul _ _ _) (and_congr Iff.rfl (and_congr (mul _ _ _) (and_congr (mul _ _ _)
      ((drawn_add p t q e).trans (shift_add p t q e).symm))))))))

theorem positive_values (x y q t : X) :
    PositiveValues K x y q t ↔ Projective.metric (Links K) e true x y q t := by
  have v := paired_balance d (positive_entry d) x y q t
  refine ⟨?_,fun m => ⟨_,_,(identified d).1,v.mpr m⟩⟩
  rintro ⟨_,_,c,b⟩
  obtain ⟨rfl,rfl⟩ := (identified d).2.1 _ _ c
  exact v.mp b

theorem negative_values (x y q t : X) :
    NegativeValues K x y q t ↔ Projective.metric (Links K) e false x y q t := by
  have v := paired_balance d (negative_entry d) x y q t
  refine ⟨?_,fun m => ⟨_,_,(identified d).1,v.mpr m⟩⟩
  rintro ⟨_,_,c,b⟩
  obtain ⟨rfl,rfl⟩ := (identified d).2.1 _ _ c
  exact v.mp b

#print axioms PositiveEntry
#print axioms NegativeEntry
#print axioms PairedBalance
#print axioms PositiveValues
#print axioms NegativeValues
#print axioms ValueGraph
#print axioms positive_entry
#print axioms negative_entry
#print axioms paired_balance
#print axioms positive_values
#print axioms negative_values
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
