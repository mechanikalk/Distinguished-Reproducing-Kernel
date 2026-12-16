import SignedReorderReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

/-- Each cell holds exactly one row and contains all its names. -/
theorem hs_output_rows (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z)) (x y : X) :
    ∃ a, K x y a ∧ ∀ z, K x y z ↔ SameRow Q a z := by
  rcases face with k|l
  · obtain ⟨a,h,_⟩ := (ac_total w x y).1
    exact ⟨a,(k x y a).mpr h,fun z => (k x y z).trans
      ⟨ac_compact_unique w h,fun p => (ac_move w am_refl am_refl p).1 h⟩⟩
  obtain ⟨a,h,_⟩ := (ac_total w x y).2
  exact ⟨a,(l x y a).mpr h,fun z => (l x y z).trans
    ⟨ac_partner_unique w h,fun p => (ac_move w am_refl am_refl p).2 h⟩⟩

theorem hs_output_star (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z))
    (xy : K x y a) (yx : K y x b) : am_star Q e o a b := by
  rcases face with k|l
  · exact (ac_hermitian w).1 ((k x y a).mp xy) ((k y x b).mp yx)
  exact (ac_hermitian w).2 ((l x y a).mp xy) ((l y x b).mp yx)

/-- Exact fibre agreement compares outputs at different positions.
    The first conjunct also rules out missing and multiple rows. -/
def hs_pattern (Q : X → X → Prop) (K U : X → X → X → Prop) :=
  (∀ x y, ∃ a, U x y a ∧ ∀ z, U x y z ↔ SameRow Q a z) ∧
  (∀ x y u v, (∃ z, K x y z ∧ K u v z) ↔ ∃ z, U x y z ∧ U u v z)

theorem hs_reorder_pattern (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z))
    (pick : ∀ z, B z ∨ ¬ B z)
    (eq : ∀ x y z, U x y z ↔ hs_reorder B K x y z)
    (rows : ∀ {a b}, SameRow Q a b → (B a ↔ B b))
    (adj : ∀ {a b}, am_star Q e o a b → (B a ↔ B b)) :
    hs_pattern Q K U := by
  have common (x y u v) (a : X) (xy : K x y a) (uv : K u v a) :
      ∃ b, K y x b ∧ K v u b ∧ (B a ↔ B b) := by
    obtain ⟨b,yx,_⟩ := hs_output_rows w face y x
    obtain ⟨c,vu,fibre⟩ := hs_output_rows w face v u
    have ab := hs_output_star w face xy yx
    have ac := hs_output_star w face uv vu
    exact ⟨b,yx,(fibre b).mpr (am_star_congr w ac ab am_refl),adj ab⟩
  constructor
  · intro x y
    obtain ⟨a,xy,h⟩ := hs_output_rows w face x y
    obtain ⟨b,yx,g⟩ := hs_output_rows w face y x
    have sides := adj (hs_output_star w face xy yx)
    rcases pick a with p|p
    · have q := sides.mp p
      refine ⟨b,(hs_reorder_at eq q).mpr yx,?_⟩
      intro z
      constructor
      · intro hz
        rcases (eq x y z).mp hz with ⟨_,k⟩|⟨nz,k⟩
        · exact (g z).mp k
        exact (nz ((rows ((h z).mp k)).mp p)).elim
      intro bz
      exact (hs_reorder_at eq ((rows bz).mp q)).mpr ((g z).mpr bz)
    refine ⟨a,(hs_reorder_off eq p).mpr xy,?_⟩
    intro z
    constructor
    · intro hz
      rcases (eq x y z).mp hz with ⟨pz,k⟩|⟨_,k⟩
      · exact (p (sides.mpr ((rows ((g z).mp k)).mpr pz))).elim
      exact (h z).mp k
    intro az
    exact (hs_reorder_off eq (fun t => p ((rows az).mpr t))).mpr ((h z).mpr az)
  intro x y u v
  constructor
  · rintro ⟨a,xy,uv⟩
    rcases pick a with p|p
    · obtain ⟨b,yx,vu,h⟩ := common x y u v a xy uv
      exact ⟨b,(hs_reorder_at eq (h.mp p)).mpr yx,(hs_reorder_at eq (h.mp p)).mpr vu⟩
    exact ⟨a,(hs_reorder_off eq p).mpr xy,(hs_reorder_off eq p).mpr uv⟩
  rintro ⟨a,xy,uv⟩
  rcases pick a with p|p
  · obtain ⟨b,h,g,_⟩ := common y x v u a ((hs_reorder_at eq p).mp xy) ((hs_reorder_at eq p).mp uv)
    exact ⟨b,h,g⟩
  exact ⟨a,(hs_reorder_off eq p).mp xy,(hs_reorder_off eq p).mp uv⟩

/-- With the same partition into output rows, testing one scalar
    column at the unit already tests every ordered entry. -/
theorem hs_column_exact (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pattern : hs_pattern Q K U) :
    (∀ x y z, K x y z ↔ U x y z) ↔
      ∀ a z, Aligned Q e a → (K a e z ↔ U a e z) := by
  refine ⟨fun h a z _ => h a e z,?_⟩
  intro col x y z
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨t,kt,ke⟩ := (hs_value_cells w first second xy (ap_scalar w xy.1)).1
  obtain ⟨v,vt,ve⟩ := (pattern.2 x y a e).mp ⟨t,kt,ke⟩
  have through {T : X → X → X → Prop}
      (cells : ∀ i j, ∃ b, T i j b ∧ ∀ r, T i j r ↔ SameRow Q b r)
      {u : X} (p : T x y u) (q : T a e u) : T x y z ↔ T a e z := by
    obtain ⟨_,_,g⟩ := cells x y
    obtain ⟨_,_,h⟩ := cells a e
    have eq := am_trans ((g u).mp p) (am_rev ((h u).mp q))
    exact (g z).trans (Iff.trans ⟨am_trans (am_rev eq),am_trans eq⟩ (h z).symm)
  exact (through (hs_output_rows w (.inl first)) kt ke).trans
    ((col a z xy.1).trans (through pattern.1 vt ve).symm)

theorem hs_tests_unique (k : hs_face K) (h : hs_face U) (same : hs_same_tests K U) :
    ∀ x y z, K x y z ↔ U x y z := by
  obtain ⟨e,one⟩ := hs_face_unit k
  obtain ⟨_,_,_,_,_,_,g,p,c⟩ := hs_face_channel k one
  obtain ⟨a,t⟩ := one
  have u : hs_unit U e := ⟨a,(same.1 a e).mp t⟩
  have d := (hs_resolve_unique g p (hs_forget_direction c) h u same.2.2.1).1
  exact fun x y z => (hs_resolve_fixed k x y z).symm.trans (d x y z)

/-- The calibrated column characterizes validity at fixed incidence
    and unit, inside the class with the same comparison pattern. -/
theorem hs_column_valid (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (same : hs_same_tests K U) (pattern : hs_pattern Q K U) :
    hs_face U ↔ ∀ a z, Aligned Q e a → (K a e z ↔ U a e z) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  have k := (hs_face_of sol).1
  refine Iff.trans ?_ (hs_column_exact w first second pattern)
  constructor
  · exact fun h => hs_tests_unique k h same
  intro eq
  exact (hs_face_of (hs_replace_tables sol (fun x y z => (eq x y z).symm)
    (fun _ _ _ => Iff.rfl))).1

#print axioms hs_output_rows
#print axioms hs_output_star
#print axioms hs_pattern
#print axioms hs_reorder_pattern
#print axioms hs_column_exact
#print axioms hs_tests_unique
#print axioms hs_column_valid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
