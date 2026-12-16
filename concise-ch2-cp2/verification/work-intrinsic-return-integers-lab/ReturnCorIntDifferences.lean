import ReturnCorBase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}

open NativeIncidencePlane (Numeral)
variable {α β γ δ : Nat}

/-- A signed displacement between two finite marks on the recovered axis. -/
def cor_int_diff (Q : X → X → Prop) (e f : X) (α β : Nat) (x : X) : Prop :=
  ∃ a b, Numeral Q e f α a ∧ Numeral Q e f β b ∧ Plus Q e f b x a

theorem cor_int_diff_fixed (p : Spine Q e f o) (k : cor_int_diff Q e f α β x) :
    Adjoint Q e f x x := by
  obtain ⟨a,b,ha,hb,bx⟩ := k
  obtain ⟨_,_,ma,ua⟩ := Temperature.index_value p α
  obtain ⟨_,_,mb,ub⟩ := Temperature.index_value p β
  obtain rfl := ua _ ha
  obtain rfl := ub _ hb
  exact norm_fixed_gap p (mark_fixed p mb) (mark_fixed p ma) bx

theorem cor_int_diff_sign (s : Start Q e f o) (k : cor_int_diff Q e f α β x) :
    SquareValue Q e f x ↔ β ≤ α := by
  obtain ⟨a,b,ha,hb,bx⟩ := k
  have p := s.1.spine
  constructor
  · intro sq
    apply Nat.le_of_not_gt
    intro lt
    have strict := (Temperature.index_order p s.from_contact ha hb).mpr lt
    exact strict.2 (norm_antisymm p (Temperature.index_le p s.from_contact ha hb (Nat.le_of_lt lt))
      ⟨_,sq,bx⟩)
  intro le
  obtain ⟨_,sq,add⟩ := Temperature.index_le p s.from_contact hb ha le
  exact (Seed.moves p.incidence p.moves).cancel p.origin add bx ▸ sq

theorem cor_int_diff_add (p : Spine Q e f o) (hx : cor_int_diff Q e f α β x)
    (hy : cor_int_diff Q e f γ δ y) (k : Plus Q e f x y z) :
    cor_int_diff Q e f (α+γ) (β+δ) z := by
  obtain ⟨a,b,ha,hb,bx⟩ := hx
  obtain ⟨c,d,hc,hd,dy⟩ := hy
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,ac⟩ := m.sum_exists p.origin (numeral_radial ha) (numeral_radial hc)
  obtain ⟨_,bd⟩ := m.sum_exists p.origin (numeral_radial hb) (numeral_radial hd)
  exact ⟨_,_,History.index_sum p ha hc ac,History.index_sum p hb hd bd,
    p.plus_medial bd k bx dy ac⟩

theorem cor_int_diff_neg (p : Spine Q e f o) (hx : cor_int_diff Q e f α β x)
    (k : Plus Q e f x y o) : cor_int_diff Q e f β α y := by
  obtain ⟨a,b,ha,hb,bx⟩ := hx
  have m := Seed.moves p.incidence p.moves
  have ob := m.commute p.origin (m.plus_zero (numeral_radial hb) p.origin)
  exact ⟨b,a,hb,ha,m.commute p.origin
    (add_chain p (m.commute p.origin k) (m.commute p.origin bx) ob)⟩

theorem cor_int_diff_scale (p : Spine Q e f o) (hx : cor_int_diff Q e f α β x)
    (hy : Numeral Q e f γ y) (k : Times Q e f x y z) :
    cor_int_diff Q e f (α*γ) (β*γ) z := by
  obtain ⟨a,b,ha,hb,bx⟩ := hx
  obtain ⟨_,ay⟩ := p.product (numeral_radial ha) (numeral_radial hy)
  obtain ⟨_,by'⟩ := p.product (numeral_radial hb) (numeral_radial hy)
  exact ⟨_,_,History.index_product p ha hy ay,History.index_product p hb hy by',
    p.right_dist bx by' k ay⟩

theorem cor_int_diff_mul (p : Spine Q e f o) (hx : cor_int_diff Q e f α β x)
    (hy : cor_int_diff Q e f γ δ y) (k : Times Q e f x y z) :
    cor_int_diff Q e f (α*γ+β*δ) (β*γ+α*δ) z := by
  obtain ⟨c,d,hc,hd,dy⟩ := hy
  have m := Seed.moves p.incidence p.moves
  have rx := (product_axes k).1
  obtain ⟨_,xc⟩ := p.product rx (numeral_radial hc)
  obtain ⟨_,xd⟩ := p.product rx (numeral_radial hd)
  obtain ⟨_,neg⟩ := m.solve p.origin (product_axis xd) (zero_axis p.origin)
  have oz := m.commute p.origin (m.plus_zero (product_axis k) p.origin)
  have total := add_chain p (m.commute p.origin neg) (p.left_dist dy xd k xc) oz
  exact cor_int_diff_add p (cor_int_diff_scale p hx hc xc)
    (cor_int_diff_neg p (cor_int_diff_scale p hx hd xd) neg) (m.commute p.origin total)

#print axioms cor_int_diff
#print axioms cor_int_diff_fixed
#print axioms cor_int_diff_sign
#print axioms cor_int_diff_add
#print axioms cor_int_diff_neg
#print axioms cor_int_diff_scale
#print axioms cor_int_diff_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

