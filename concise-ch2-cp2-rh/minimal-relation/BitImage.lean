import BitOpposite

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q D R : X → X → Prop}
variable {e : X} {K L : X → X → X → Prop}

/-- A single bit per ordered pair. The output has a constant row in
    the same face. No mark, blank, or second face is named. -/
def bit_trace (K : X → X → X → Prop) (x y : X) : Prop :=
  ∃ z w, K x y z ∧ ∀ t, K z t w

/-- Identify the bit with the actual zero output of the compact cubic.
    The returned relation is already symmetric before closing under swap. -/
theorem bit_zero (s : rax_solution Q e K L) :
    ∃ o, Origin Q o ∧ (∀ x y, bit_trace K x y ↔ K x y o) ∧
      Equivalent (bit_trace K) (Links K) := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have zero := ra_origin w
  have level := (hs_links_cells w k l).1
  have constant (t : X) : K o t e :=
    (k o t e).mpr ⟨o,ap_zero w t,e,e,((an_group w).reversible.toProbeSum.zero zero e).2,
      am_one_left,am_one_left⟩
  have eq (x y : X) : bit_trace K x y ↔ K x y o :=
    ⟨fun h => (level x y).mp (.inl h),fun h => ⟨o,e,h,constant⟩⟩
  exact ⟨o,zero,eq,fun x y => (eq x y).trans (level x y).symm⟩

/-- A semantic description used to verify the intrinsic test. Neither
    this predicate nor a solution is an input to bit_return. -/
def bit_from (Q D : X → X → Prop) : Prop :=
  ∃ e K L, Q e e ∧ rax_solution Q e K L ∧ Equivalent D (bit_trace K)

/-- Re-express the image for an arbitrary proposed positive table.
    In particular the same trace works for every admissible mark. -/
theorem bit_encode (Q D : X → X → Prop) :
    bit_from Q D ↔ bit_datum Q ∧ Equivalent D (bit_turn Q) := by
  constructor
  · rintro ⟨e,K,L,ee,s,eq⟩
    obtain ⟨_,_,_,zero⟩ := bit_zero s
    exact ⟨polar_recover s ee,fun x y =>
      (eq x y).trans ((zero x y).trans ((bit_levels s ee).1 x y).symm)⟩
  rintro ⟨valid,eq⟩
  obtain ⟨⟨e,ee⟩,all⟩ := polar_select valid
  obtain ⟨s,_⟩ := all e ee
  obtain ⟨_,_,_,zero⟩ := bit_zero s
  exact ⟨e,_,_,ee,s,fun x y =>
    (eq x y).trans (((bit_levels s ee).1 x y).trans (zero x y).symm)⟩

/-- Exact recognition and pointwise inversion on the same names. -/
theorem bit_decode (D Q : X → X → Prop) :
    bit_from Q D ↔ bit_compact D ∧ Equivalent Q (bit_turn D) := by
  constructor
  · rintro ⟨e,K,L,ee,s,eq⟩
    obtain ⟨_,_,_,zero⟩ := bit_zero s
    have first : Equivalent D (Links K) := fun x y => (eq x y).trans (zero x y)
    have t := (hs_input_faces s).mpr (.inl first)
    have off : ¬ D e e := fun h => (hs_face_order s).1 ((first e e).mp h)
    obtain ⟨u,change⟩ := bit_exchange t
    exact ⟨⟨e,un_support.mpr ⟨K,L,t⟩,off⟩,fun x y => (unitrow_readback s ee x y).trans
      (unitrow_readback u (change.mpr off) x y).symm⟩
  rintro ⟨⟨e,frame,off⟩,eq⟩
  obtain ⟨K,L,s⟩ := un_support.mp frame
  obtain ⟨t,change⟩ := bit_exchange s
  have loop := change.mpr off
  have second : Equivalent Q (Links L) :=
    fun x y => (eq x y).trans (unitrow_readback t loop x y)
  obtain ⟨_,_,_,zero⟩ := bit_zero s
  exact ⟨e,K,L,(eq e e).mpr loop,(hs_input_faces s).mpr (.inr second),
    fun x y => (bit_off s off x y).trans (zero x y).symm⟩

/-- Both descriptions are exact for arbitrary binary relations. -/
theorem bit_image (D : X → X → Prop) :
    (bit_compact D ↔ ∃ Q, bit_from Q D) ∧
    (bit_datum D ↔ ∃ R, bit_from D R) ∧
    (∀ Q R, bit_from Q D → bit_from R D → Equivalent Q R) ∧
    (∀ Q R, bit_from D Q → bit_from D R → Equivalent Q R) := by
  refine ⟨⟨fun h => ⟨_,(bit_decode D _).mpr ⟨h,fun _ _ => Iff.rfl⟩⟩,?_⟩,
    ⟨fun h => ⟨_,(bit_encode D _).mpr ⟨h,fun _ _ => Iff.rfl⟩⟩,?_⟩,?_,?_⟩
  · rintro ⟨Q,h⟩
    exact ((bit_decode D Q).mp h).1
  · rintro ⟨R,h⟩
    exact ((bit_encode D R).mp h).1
  · intro Q R h k x y
    exact (((bit_decode D Q).mp h).2 x y).trans (((bit_decode D R).mp k).2 x y).symm
  intro Q R h k x y
  exact (((bit_encode D Q).mp h).2 x y).trans (((bit_encode D R).mp k).2 x y).symm

#print axioms bit_trace
#print axioms bit_zero
#print axioms bit_from
#print axioms bit_encode
#print axioms bit_decode
#print axioms bit_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
