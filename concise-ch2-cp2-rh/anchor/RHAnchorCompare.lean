import RHAnchorDetect

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Any two admissible marks produce the same pattern of repetitions
    at fixed input positions. The outputs themselves may change. -/
theorem anchor_repeat (s : rax_solution Q e K L) (t : rax_solution Q i U V) :
    (∀ x y u v, (∃ z, K x y z ∧ K u v z) ↔ ∃ z, U x y z ∧ U u v z) ∧
    (∀ x y u v, (∃ z, L x y z ∧ L u v z) ↔ ∃ z, V x y z ∧ V u v z) := by
  obtain ⟨R,d,g,_,ei⟩ := (act_orbit s).mp ⟨U,V,t⟩
  have h := act_labels s t d ei g
  constructor
  · intro x y u v
    constructor
    · rintro ⟨a,ha,ka⟩
      obtain ⟨b,ab⟩ := d.left a
      exact ⟨b,(h x y a b ab).1.mp ha,(h u v a b ab).1.mp ka⟩
    rintro ⟨b,hb,kb⟩
    obtain ⟨a,ab⟩ := d.right b
    exact ⟨a,(h x y a b ab).1.mpr hb,(h u v a b ab).1.mpr kb⟩
  intro x y u v
  constructor
  · rintro ⟨a,ha,ka⟩
    obtain ⟨b,ab⟩ := d.left a
    exact ⟨b,(h x y a b ab).2.mp ha,(h u v a b ab).2.mp ka⟩
  rintro ⟨b,hb,kb⟩
  obtain ⟨a,ab⟩ := d.right b
  exact ⟨a,(h x y a b ab).2.mpr hb,(h u v a b ab).2.mpr kb⟩

theorem anchor_links (a : hs_face K) (b : hs_face U)
    (eq : ∀ x y u v, (∃ z, K x y z ∧ K u v z) ↔ ∃ z, U x y z ∧ U u v z) :
    Equivalent (Links K) (Links U) := by
  let E (x y u v : X) := ∃ z, K x y z ∧ K u v z
  have k := anchor_detect (E:=E) a (fun _ _ _ _ => Iff.rfl)
  have u := anchor_detect (E:=E) b eq
  exact fun x y => (k x y).symm.trans (u x y)

/-- A second solution has the same coincidences on even one face
    exactly when it uses one of the two original presentations. -/
theorem anchor_rival (s : rax_solution Q e K L) (t : rax_solution R i U V) :
    ((∀ x y u v, (∃ z, K x y z ∧ K u v z) ↔ ∃ z, U x y z ∧ U u v z) ∨
     (∀ x y u v, (∃ z, L x y z ∧ L u v z) ↔ ∃ z, V x y z ∧ V u v z)) ↔
      Equivalent R (Links K) ∨ Equivalent R (Links L) := by
  constructor
  · intro h
    obtain ⟨k,l⟩ := hs_face_of s
    obtain ⟨u,v⟩ := hs_face_of t
    obtain ⟨a,b⟩ := act_overlap s t (h.imp (anchor_links k u) (anchor_links l v))
    exact ((hs_input_faces t).mp t).imp
      (fun d x y => (d x y).trans (a x y).symm)
      (fun d x y => (d x y).trans (b x y).symm)
  exact fun side => .inl (anchor_repeat ((hs_input_faces s).mpr side) t).1

/-- One shared nonblank answer on either face determines the unit
    row and hence every entry on both. At a blank answer every
    possible unit agrees. -/
theorem anchor_compare (s : rax_solution Q e K L) (t : rax_solution Q i U V) :
    (Contact.Row Q e i ↔
      (∀ x y z, K x y z ↔ U x y z) ∧ (∀ x y z, L x y z ↔ V x y z)) ∧
    (∀ x y z, K x y z → (U x y z ↔ Origin Q z ∨ Contact.Row Q e i)) ∧
    (∀ x y z, L x y z → (V x y z ↔ Origin Q z ∨ Contact.Row Q e i)) ∧
    (∀ x y a b, K x y a → L x y b → ((U x y a ∧ V x y b) ↔ Contact.Row Q e i)) := by
  refine ⟨calibration_unique s t (fun _ _ _ => Iff.rfl),?_,?_,?_⟩
  · intro x y z out
    exact (act_read t x y z).1.symm.trans ((anchor_read s x y z i).1 out)
  · intro x y z out
    exact (act_read t x y z).2.symm.trans ((anchor_read s x y z i).2 out)
  intro x y a b ka lb
  exact (and_congr (act_read t x y a).1.symm (act_read t x y b).2.symm).trans
    (anchor_pair s ka lb i)

/-- Sharpness. Replacing the unit by its opposite preserves all
    output coincidences and every blank entry. It changes every
    nonblank output, on both faces at once. -/
theorem anchor_limit (s : rax_solution Q e K L) :
    ∃ i U V, rax_solution Q i U V ∧ ¬ Contact.Row Q e i ∧
      (DistinctAxis Q e → DistinctAxis Q i) ∧
      (∀ x y u v, (∃ z, K x y z ∧ K u v z) ↔ ∃ z, U x y z ∧ U u v z) ∧
      (∀ x y u v, (∃ z, L x y z ∧ L u v z) ↔ ∃ z, V x y z ∧ V u v z) ∧
      (∀ x y z, K x y z → (U x y z ↔ Origin Q z)) ∧
      (∀ x y z, L x y z → (V x y z ↔ Origin Q z)) ∧
      ¬ ((∀ x y z, K x y z ↔ U x y z) ∧ (∀ x y z, L x y z ↔ V x y z)) := by
  obtain ⟨i,U,V,t,ne,pin,diff⟩ := act_opposite s
  obtain ⟨k,l⟩ := anchor_repeat s t
  obtain ⟨_,a,b,_⟩ := anchor_compare s t
  have drop (z : X) : Origin Q z ∨ Contact.Row Q e i ↔ Origin Q z :=
    ⟨fun h => h.resolve_right ne,Or.inl⟩
  exact ⟨i,U,V,t,ne,pin,k,l,fun x y z h => (a x y z h).trans (drop z),
    fun x y z h => (b x y z h).trans (drop z),diff⟩

#print axioms anchor_repeat
#print axioms anchor_links
#print axioms anchor_rival
#print axioms anchor_compare
#print axioms anchor_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
