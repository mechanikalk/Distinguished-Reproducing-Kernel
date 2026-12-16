import GlueNative

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SharedMiddle
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle
variable {X : Type} {K : X → X → X → Prop} {e f o a b z u : X} {d h : X → X}

/-- Two specified old neighbors suffice to identify the entire new row. -/
theorem two_link_pin (r : ReturnsAt K e f o)
    (edge : ∀ x y, Links K x y ↔ Links K (d x) (h y))
    (ne : a≠b) (za : Links K z a) (zb : Links K z b)
    (ua : Links K u (h a)) (ub : Links K u (h b)) :
    SameRow (Links K) (d z) u := by
  have sep : h a ≠ h b := by
    intro eq
    apply r.thin _ ne
    intro c
    have ac : Links K c a ↔ Links K c b := by
      apply (edge c a).trans
      rw [eq]
      exact (edge c b).symm
    exact ⟨fun i => links_swap (ac.mp (links_swap i)),fun i => links_swap (ac.mpr (links_swap i))⟩
  exact unseparated_rows r fun diff => incidence_rectangle r.spine
    ⟨d z,u,h a,h b,diff,sep,(edge z a).mp za,ua,(edge z b).mp zb,ub⟩

/-- The middle representative may depend on the two neighbors.
    Only forward carriage of these four old contacts is tested. -/
theorem fork_rows (r : ReturnsAt K e f o)
    (cross : ∀ x y c, K x y c ↔ K (d x) (h y) c)
    (zero : SameRow (Links K) (d o) (h o)) (z : X) :
    (∀ a b, a≠b → Links K z a → Links K z b →
      ∃ u, (Links K (d a) u ∧ Links K u (h a)) ∧
        (Links K (d b) u ∧ Links K u (h b))) ↔ SameRow (Links K) (d z) (h z) := by
  have edge := crossed_links r cross
  constructor
  · intro test
    apply unseparated_rows r
    intro diff
    have oz : Origin (Links K) z := by
      intro y zy
      obtain ⟨a,b,ne,za,zb⟩ := r.source.1.two_neighbors r.source.self_read z ⟨y,zy⟩
      obtain ⟨u,⟨au,ua⟩,⟨bu,ub⟩⟩ := test a b ne za zb
      have rev : ∀ x y, Links K x y ↔ Links K (h x) (d y) :=
        fun x y => ⟨fun i => links_swap ((edge y x).mp (links_swap i)),
          fun i => links_swap ((edge y x).mpr (links_swap i))⟩
      have l := two_link_pin r edge ne za zb ua ub
      have k := two_link_pin r rev ne za zb (links_swap au) (links_swap bu)
      exact r.thin (fun w => (l w).trans (k w).symm) diff
    exact r.thin (r.spine.pin oz ▸ zero) diff
  intro row a b _ za zb
  have keep (x : X) (zx : Links K z x) : Links K (d x) (h z) ∧ Links K (h z) (h x) :=
    ⟨(edge x z).mp (links_swap zx),(row _).mp ((edge z x).mp zx)⟩
  exact ⟨h z,keep a za,keep b zb⟩

/-- Finite agreement at one point already decides its entire row.
    The forward implication uses only the batch consisting of the
    middle point and two of its neighbors. -/
theorem batch_middle (r : ReturnsAt K e f o)
    (cross : ∀ x y c, K x y c ↔ K (d x) (h y) c)
    (zero : SameRow (Links K) (d o) (h o)) (z : X) :
    (∀ S : X → Prop, Batch S → S z → ∃ u, ∀ x, S x → Links K z x →
      Links K (d x) u ∧ Links K u (h x)) ↔ SameRow (Links K) (d z) (h z) := by
  constructor
  · intro test
    apply (fork_rows r cross zero z).mp
    intro a b _ za zb
    obtain ⟨u,keep⟩ := test _ (Release.insert b (Release.insert a (Release.single z)))
      (.inl (.inl rfl))
    exact ⟨u,keep a (.inl (.inr rfl)) za,keep b (.inr rfl) zb⟩
  intro same _ _ _
  obtain ⟨u,l,k⟩ := (middle_iff_row r cross zero z).mpr same
  exact ⟨u,fun x _ zx => ⟨(l x).mp (links_swap zx),(k x).mp zx⟩⟩

/-- The witnesses for different batches need no compatibility law.
    Both maps recover every original label on the entire table. -/
theorem batch_return (r : ReturnsAt K e f o)
    (cross : ∀ x y c, K x y c ↔ K (d x) (h y) c)
    (zero : SameRow (Links K) (d o) (h o)) :
    (∀ S : X → Prop, Batch S → ∀ z, S z → ∃ u, ∀ x, S x → Links K z x →
      Links K (d x) u ∧ Links K u (h x)) ↔
    ((∀ x y c, K x y c ↔ K (d x) (d y) c) ∧
      (∀ x y c, K x y c ↔ K (h x) (h y) c)) := by
  constructor
  · intro test
    have row (z : X) := (batch_middle r cross zero z).mp (fun S fs => test S fs z)
    have edge := crossed_links r cross
    exact (middle_iff_return r cross).mp ⟨zero,h,fun z => ⟨fun x => edge x z,
      fun y => (edge z y).trans (row z _)⟩⟩
  rintro ⟨_,k⟩ _ _ z _
  exact ⟨h z,fun x _ zx => ⟨(crossed_links r cross x z).mp (links_swap zx),
    (crossed_links r k z x).mp zx⟩⟩

/-- One scale in a generated stage sees every point of a given batch.
    The scale can depend on the batch. -/
theorem batch_visible (r : ReturnsAt K e f o) (uniq : Range.Unique K)
    {S : X → Prop} (fs : Batch S) :
    ∃ n m, Growth.Stage K n m ∧ ∀ x, S x → History.Visible K e f m x := by
  obtain ⟨n,m,sm,get⟩ := (Range.unique_batch r).mp uniq S fs
  refine ⟨n,m,sm,?_⟩
  intro x sx
  obtain ⟨w,u,wt,mw,eu⟩ := get x sx
  exact ⟨2,1,w,u,Nat.le_refl _,Nat.le.step (Nat.le_refl _),
    (Temperature.represented r).mpr wt,mw,eu⟩

/-- Each resolution may use a fresh middle point. With unique radial
    range, retention at the generated resolutions is equivalent to
    separate exact return of both maps. -/
theorem visible_middle (r : ReturnsAt K e f o) (uniq : Range.Unique K)
    (cross : ∀ x y c, K x y c ↔ K (d x) (h y) c)
    (zero : SameRow (Links K) (d o) (h o)) :
    (∀ n m, Growth.Stage K n m → ∀ z, History.Visible K e f m z →
      ∃ u, ∀ x, History.Visible K e f m x → Links K z x →
        Links K (d x) u ∧ Links K u (h x)) ↔
    ((∀ x y c, K x y c ↔ K (d x) (d y) c) ∧
      (∀ x y c, K x y c ↔ K (h x) (h y) c)) := by
  constructor
  · intro test
    apply (batch_return r cross zero).mp
    intro S fs z sz
    obtain ⟨n,m,sm,all⟩ := batch_visible r uniq fs
    obtain ⟨u,keep⟩ := test n m sm z (all z sz)
    exact ⟨u,fun x sx => keep x (all x sx)⟩
  rintro ⟨_,k⟩ _ _ _ z _
  exact ⟨h z,fun x _ zx => ⟨(crossed_links r cross x z).mp (links_swap zx),
    (crossed_links r k z x).mp zx⟩⟩

#print axioms two_link_pin
#print axioms fork_rows
#print axioms batch_middle
#print axioms batch_return
#print axioms batch_visible
#print axioms visible_middle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SharedMiddle
