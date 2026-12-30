import RHUnitRowReading


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Two positive cells in the same column agree. A test preserves
    the direction of its input, so a positive output forces the
    whole original row. -/
theorem unitrow_column (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (et : Q e t) (kt : Q k t) :
    Contact.Match Q e t k t := by
  have sym := unitrow_symmetry h
  apply raw_transpose sym
  apply (reread_agree sym (unitrow_orbit h) t e e k (sym _ _ et)).mpr
  intro z tz
  exact ⟨fun ez => sym _ _ ((ge_touch (frame_direction.mp tz) (sym _ _ et)
    (sym _ _ ez) k).mp (sym _ _ kt)), fun kz => sym _ _ ((ge_touch
    (frame_direction.mp tz) (sym _ _ kt) (sym _ _ kz) e).mp (sym _ _ et))⟩

theorem unitrow_shared (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (kk : Q k k)
    (et : Q e t) (kt : Q k t) : Contact.Match Q e e k k :=
  raw_chain (raw_flip (unitrow_positive h ee (.inl am_refl) et))
    (raw_chain (unitrow_column h et kt) (unitrow_positive h kk (.inl am_refl) kt))

/-- A failed test of the second unit would exclude every shared
    contact. That puts the second unit on the first direction,
    where agreement already follows from the row test. -/
theorem unitrow_pin (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (kk : Q k k)
    (p : Contact.Paired Q H G) (ei : H e i) (kj : H k j) (ie : Q i e) : Q j k := by
  have sym := unitrow_symmetry h
  rcases unitrow_decide h kk j with kj'|miss
  · exact sym _ _ kj'
  have ek : Contact.A Q e k :=
    .inr (fun ⟨t,et,kt⟩ => miss (sym _ _
      ((unitrow_shared h ee kk et kt H G p i j ei kj).mp ie)))
  exact (unitrow_positive h ee ek kk H G p j i kj ei).mpr ie

theorem unitrow_diagonal (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (kk : Q k k) :
    Contact.Match Q e e k k :=
  fun _ _ p _ _ ei kj => ⟨unitrow_pin h ee kk p ei kj,unitrow_pin h kk ee p kj ei⟩

/-- One comparison for every original positive entry. -/
theorem unitrow_contact (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (xy : Q x y) :
    Contact.Match Q x y e e := by
  obtain ⟨k,_,_,kk,kx,_⟩ := unitrow_cover h.2 xy
  exact raw_chain (unitrow_positive h kk kx xy) (unitrow_diagonal h kk ee)

#print axioms unitrow_column
#print axioms unitrow_shared
#print axioms unitrow_pin
#print axioms unitrow_diagonal
#print axioms unitrow_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
