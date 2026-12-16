import NativeIncidenceHeightSelection
import NativeIncidenceHeightWitness

/-! The first and second powers stay within the incidence height, but their
unit readings occur while further strict row restrictions are possible. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Radial Plus Times)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o h a t : X} {F : (X → Prop) → Prop}

theorem OrbitSource.early_reading (s : OrbitSource K e f o)
    (diag : ∀ z, K e e z ↔ z=t) (r : RowReading (Links K) e e e F t) (n : ∃ V, Narrow (Links K) F V) :
    WithinHeight K ∧ ¬ FillsHeight K := by
  constructor
  · intro u z mark k
    obtain rfl := (s.unit_only u).mp mark
    obtain rfl := (diag z).mp k
    exact ⟨F,r⟩
  intro fills
  exact fills e t ((s.unit_only e).mpr rfl) ((diag t).mpr rfl) F n r

theorem OrbitSource.first_stage (s : OrbitSource K e f o) (two : Plus (Links K) e f e e h) :
    RowStages (Links K) (fun u v => SymmetryProduct K e o u h v) e
      (Narrow (Links K) (fun U => ∀ x, U x)) h := by
  have p := s.site.2.2
  have mul := axis_product p s.site.1.2.2.1
  exact (RowStages.seed _ _ _).more (height_from_corner s.site.2.2 s.unsigned.1).1 ((mul _ _ _).mpr (p.unit_left two.1))

theorem OrbitSource.first_low (s : OrbitSource K e f o) (two : Plus (Links K) e f e e h)
    (diag : ∀ z, K e e z ↔ z=h) : WithinHeight K ∧ ¬ FillsHeight K :=
  s.early_reading diag ((s.paired_reading e e _ _).mpr
    ⟨h,(s.height_unit _).mpr two,s.first_stage two⟩) (height_from_corner s.site.2.2 s.unsigned.1).2.1

theorem OrbitSource.square_low (s : OrbitSource K e f o) (two : Plus (Links K) e f e e h)
    (sq : Times (Links K) e f h h a) (diag : ∀ z, K e e z ↔ z=a) :
    WithinHeight K ∧ ¬ FillsHeight K := by
  have mul := axis_product s.site.2.2 s.site.1.2.2.1
  have path := (s.first_stage two).more (height_from_corner s.site.2.2 s.unsigned.1).2.1 ((mul _ _ _).mpr sq)
  exact s.early_reading diag ((s.paired_reading e e _ _).mpr
    ⟨h,(s.height_unit _).mpr two,path⟩) (height_from_corner s.site.2.2 s.unsigned.1).2.2.1

theorem low_source (d : DualTests Q e f o) :
    ∃ L, OrbitSource L e f o ∧ Equivalent Q (Links L) ∧ WithinHeight L ∧ ¬ FillsHeight L := by
  have p := d.1.geometry.spine
  have re : Radial Q e e := .inl rfl
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  obtain ⟨s,eq,diag,_⟩ := first_witness d two
  have q := s.site.2.2
  have step := (eq.plus e e e h).mp ((p.incidence.projective_plus p.moves _ _ _).mpr two)
  exact ⟨_,s,eq,s.first_low ((q.incidence.projective_plus q.moves _ _ _).mp step) diag⟩

theorem square_source (d : DualTests Q e f o) (two : Plus Q e f e e h)
    (sq : Times Q e f h h a) :
    let L := AtIndex Q e f o h
    OrbitSource L e f o ∧ Equivalent Q (Links L) ∧ (∀ z, L e e z ↔ z=a) ∧
      WithinHeight L ∧ ¬ FillsHeight L := by
  have p := d.1.geometry.spine
  have m := second_point p two
  have g := at_index d m
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have step := (add _ _ _).mpr (ops.commute p.origin (ops.plus_zero re p.origin))
  have init : Projective.exponent Q e h o e := ⟨two.1,.zero p.origin⟩
  have first := init.2.next step ((mul _ _ _).mpr (p.unit_left two.1))
  have val : Projective.exponent Q e h h a :=
    ⟨two.1,first.next ((add _ _ _).mpr two) ((mul _ _ _).mpr sq)⟩
  have hit := (degree_diagonal p g.near.anchor g.near.abelian two m a).mpr val
  have diag (z : X) : AtIndex Q e f o h e e z ↔ z=a :=
    ⟨fun hz => g.power_single e e z a hz hit,fun r => r.symm ▸ hit⟩
  obtain ⟨s,eq⟩ := power_source d m
  have q := s.site.2.2
  exact ⟨s,eq,diag,s.square_low
    ((q.incidence.projective_plus q.moves _ _ _).mp ((eq.plus _ _ _ _).mp ((add _ _ _).mpr two)))
    ((q.incidence.projective_times q.moves _ _ _).mp ((eq.times _ _ _ _).mp ((mul _ _ _).mpr sq)))
    diag⟩

#print axioms OrbitSource.early_reading
#print axioms OrbitSource.first_stage
#print axioms OrbitSource.first_low
#print axioms OrbitSource.square_low
#print axioms low_source
#print axioms square_source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
