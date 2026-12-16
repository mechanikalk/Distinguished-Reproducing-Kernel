import StreamModels
import RayTranspose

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
variable {X : Type} {K : X → X → X → Prop} {e f o x y z u : X} {d h t : X → X}

/-- The compact zero in the crossed comparison detects a link in
    either direction. No inverse or range condition is used. -/
theorem crossed_links (r : ReturnsAt K e f o)
    (cross : ∀ x y a, K x y a ↔ K (d x) (h y) a) (x y : X) :
    Links K x y ↔ Links K (d x) (h y) :=
  (compact_link r).symm.trans ((cross x y o).trans (compact_link r))

/-- The two grid coordinates have stable equality even when the point
    representatives need not. -/
theorem unseparated_rows (r : ReturnsAt K e f o) (nn : ¬ x≠y) :
    SameRow (Links K) x y := by
  have p := r.spine
  have stable {a b} (ra : Radial (Links K) e a) (rb : Radial (Links K) e b)
      (n : ¬ a≠b) : a=b := by
    have op := Seed.moves p.incidence p.moves
    obtain ⟨c,k⟩ := op.solve p.origin ra rb
    have hz : Origin (Links K) c := by
      intro i ci
      apply n
      intro eq
      subst b
      exact p.origin i (op.cancel p.origin k (op.plus_zero ra p.origin) ▸ ci)
    exact op.single p.origin (op.plus_zero ra hz) k
  obtain ⟨a,b,g⟩ := p.cover x
  obtain ⟨c,l,k⟩ := p.cover y
  have axes (eq : x=y) : a=c ∧ b=l := by
    subst y
    exact p.incidence.coords p.moves g k (fun _ => Iff.rfl)
  obtain rfl := stable g.1 k.1 (fun ne => nn (fun eq => ne (axes eq).1))
  obtain rfl := stable g.2.1 k.2.1 (fun ne => nn (fun eq => ne (axes eq).2))
  exact p.labels g k

/-- Two distinct neighbors survive under a crossed link map. If both
    links also reach u, rectangle exclusion forces the same row. -/
theorem route_pin (r : ReturnsAt K e f o)
    (edge : ∀ x y, Links K x y ↔ Links K (d x) (h y))
    (live : ¬ Origin (Links K) z) (route : ∀ y, Links K z y → Links K u (h y)) :
    SameRow (Links K) (d z) u := by
  apply unseparated_rows r
  intro diff
  apply live
  intro y zy
  obtain ⟨a,b,ne,za,zb⟩ := r.source.1.two_neighbors r.source.self_read z ⟨y,zy⟩
  have sep : h a ≠ h b := by
    intro eq
    apply r.thin _ ne
    intro c
    have ac : Links K c a ↔ Links K c b := by
      apply (edge c a).trans
      rw [eq]
      exact (edge c b).symm
    exact ⟨fun i => links_swap (ac.mp (links_swap i)),fun i => links_swap (ac.mpr (links_swap i))⟩
  exact incidence_rectangle r.spine ⟨d z,u,h a,h b,diff,sep,
    (edge z a).mp za,route a za,(edge z b).mp zb,route b zb⟩

/-- Only the old links need to be carried through the middle point.
    No coverage is needed on any nonempty row. -/
theorem live_middle (r : ReturnsAt K e f o)
    (cross : ∀ x y a, K x y a ↔ K (d x) (h y) a)
    (live : ¬ Origin (Links K) z)
    (left : ∀ x, Links K x z → Links K (d x) u)
    (right : ∀ y, Links K z y → Links K u (h y)) :
    SameRow (Links K) (d z) u ∧ SameRow (Links K) (h z) u := by
  have edge := crossed_links r cross
  refine ⟨route_pin r edge live right,route_pin r (d:=h) (h:=d) ?_ live ?_⟩
  · exact fun x y => ⟨fun i => links_swap ((edge y x).mp (links_swap i)),
      fun i => links_swap ((edge y x).mpr (links_swap i))⟩
  exact fun x i => links_swap (left x (links_swap i))

/-- At the empty row it suffices that each image sees the marked axes.
    The images may omit all other rows. -/
theorem axes_pin_origin (r : ReturnsAt K e f o)
    (cross : ∀ x y a, K x y a ↔ K (d x) (h y) a)
    (cd : ∀ a, Radial (Links K) e a ∨ Radial (Links K) f a →
      ∃ x, SameRow (Links K) a (d x))
    (ch : ∀ a, Radial (Links K) e a ∨ Radial (Links K) f a →
      ∃ x, SameRow (Links K) a (h x)) : d o=o ∧ h o=o := by
  have p := r.spine
  have edge := crossed_links r cross
  constructor
  · apply p.pin
    apply p.detect
    intro a ra i
    obtain ⟨x,m⟩ := ch a ra
    exact p.origin x ((edge o x).mpr (links_swap ((m _).mp (links_swap i))))
  apply p.pin
  apply p.detect
  intro a ra i
  obtain ⟨x,m⟩ := cd a ra
  exact p.origin x (links_swap ((edge x o).mpr ((m _).mp (links_swap i))))

/-- Once the two images agree at the origin, routing at z is
    equivalent to exact agreement of their rows at z. -/
theorem middle_iff_row (r : ReturnsAt K e f o)
    (cross : ∀ x y a, K x y a ↔ K (d x) (h y) a)
    (zero : SameRow (Links K) (d o) (h o)) (z : X) :
    (∃ u, (∀ x, Links K x z ↔ Links K (d x) u) ∧
      (∀ y, Links K z y ↔ Links K u (h y))) ↔ SameRow (Links K) (d z) (h z) := by
  constructor
  · rintro ⟨u,left,right⟩
    rcases point_origin_split r.spine z with oz|live
    · exact r.spine.pin oz ▸ zero
    obtain ⟨a,b⟩ := live_middle r cross live (fun x => (left x).mp) (fun y => (right y).mp)
    exact fun w => (a w).trans (b w).symm
  intro same
  have edge := crossed_links r cross
  exact ⟨h z,fun x => edge x z,fun y => (edge z y).trans (same _)⟩

/-- A single global middle map can always be taken to be the right map.
    Synchronizing the rows recovers every compact label under each map. -/
theorem middle_iff_return (r : ReturnsAt K e f o)
    (cross : ∀ x y a, K x y a ↔ K (d x) (h y) a) :
    (SameRow (Links K) (d o) (h o) ∧
      ∃ t : X → X, ∀ z, (∀ x, Links K x z ↔ Links K (d x) (t z)) ∧
        (∀ y, Links K z y ↔ Links K (t z) (h y))) ↔
    ((∀ x y a, K x y a ↔ K (d x) (d y) a) ∧
      (∀ x y a, K x y a ↔ K (h x) (h y) a)) := by
  constructor
  · rintro ⟨zero,t,route⟩
    have row (z : X) := (middle_iff_row r cross zero z).mp ⟨t z,route z⟩
    exact ⟨fun x y a => (cross x y a).trans (r.rows.2.2 (fun _ => Iff.rfl)
      (fun w => (row y w).symm) a), fun x y a => (cross x y a).trans
      (r.rows.2.2 (row x) (fun _ => Iff.rfl) a)⟩
  rintro ⟨l,k⟩
  have pin {m : X → X} (kept : ∀ x y a, K x y a ↔ K (m x) (m y) a) : m o=o :=
    r.spine.pin ((Temperature.ball_compact_unit r ((kept o o e).mp (r.1.1 o))).mp rfl)
  exact ⟨by rw [pin l,pin k]; exact fun _ => Iff.rfl,
    h,fun z => ⟨fun x => crossed_links r cross x z,fun y => crossed_links r k z y⟩⟩

/-- Covering just the two marked pencils also handles the empty row.
    On live rows even one-way carriage of old links suffices. -/
theorem middle_from_axes (r : ReturnsAt K e f o)
    (cross : ∀ x y a, K x y a ↔ K (d x) (h y) a)
    (cd : ∀ a, Radial (Links K) e a ∨ Radial (Links K) f a →
      ∃ x, SameRow (Links K) a (d x))
    (ch : ∀ a, Radial (Links K) e a ∨ Radial (Links K) f a →
      ∃ x, SameRow (Links K) a (h x))
    (left : ∀ x, Links K x z → Links K (d x) u)
    (right : ∀ y, Links K z y → Links K u (h y)) :
    SameRow (Links K) (d z) (h z) := by
  rcases point_origin_split r.spine z with oz|live
  · obtain ⟨l,k⟩ := axes_pin_origin r cross cd ch
    rw [r.spine.pin oz,l,k]
    exact fun _ => Iff.rfl
  obtain ⟨a,b⟩ := live_middle r cross live left right
  exact fun w => (a w).trans (b w).symm

#print axioms crossed_links
#print axioms unseparated_rows
#print axioms route_pin
#print axioms live_middle
#print axioms axes_pin_origin
#print axioms middle_iff_row
#print axioms middle_iff_return
#print axioms middle_from_axes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SharedMiddle
