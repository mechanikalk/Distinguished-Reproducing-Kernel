import RHOblique

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B U V W Z : X × X}

/-- Compare the two actions through the signed homogeneous form. -/
def FormAdjoint (Q : X → X → Prop) (e o : X) (sign : Bool)
    (R S : (X × X) → (X × X) → Prop) : Prop :=
  ∀ U V W Z t, R U V → S W Z → (hs_form Q e o sign V W t ↔ hs_form Q e o sign U Z t)

/-- The comparison is preserved against every multiple of the testing pole. -/
theorem oblique_test (w : rw_marked Q e o f M D P)
    (one : Oblique Q e o sign A B U V) (iz : hs_smul Q e o i B Z) (r : X) :
    hs_form Q e o sign U Z r ↔ hs_form Q e o sign V Z r := by
  obtain ⟨a,ub,vb⟩ := oblique_preserves w one
  obtain ⟨j,rj,ij,_⟩ := am_star_total w (ad_axis w iz.1)
  obtain ⟨_,ja,_⟩ := am_total w rj a
  constructor
  · intro h
    exact hs_second w vb ij iz.1 iz.2
      (am_move w ja am_refl am_refl (hs_unique w (hs_second w ub ij iz.1 iz.2 ja) h))
  intro h
  exact hs_second w ub ij iz.1 iz.2
    (am_move w ja am_refl am_refl (hs_unique w (hs_second w vb ij iz.1 iz.2 ja) h))

/-- Interchanging the image and testing poles gives the adjoint. -/
theorem oblique_adjoint (w : rw_marked Q e o f M D P) :
    FormAdjoint Q e o sign (Oblique Q e o sign A B) (Oblique Q e o sign B A) := by
  intro U V W Z t one two
  have get {E F G H : X × X} (h : Oblique Q e o sign E F G H) :
      ∃ i, hs_smul Q e o i E H := by
    obtain ⟨_,_,i,_,_,_,_,iz⟩ := h
    exact ⟨i,iz⟩
  obtain ⟨i,iv⟩ := get one
  obtain ⟨j,jz⟩ := get two
  refine Iff.trans ?_ (oblique_test w one jz t).symm
  constructor
  · intro h
    obtain ⟨s,_,ts,_⟩ := am_star_total w (hs_axis w h)
    exact hs_swap w ((oblique_test w two iv s).mp (hs_swap w h ts)) (am_star_rev w ts)
  intro h
  obtain ⟨s,_,ts,_⟩ := am_star_total w (hs_axis w h)
  exact hs_swap w ((oblique_test w two iv s).mpr (hs_swap w h ts)) (am_star_rev w ts)

/-- A live oblique projection is self-adjoint exactly when the two poles
    have the same polar. Even on the indefinite face, the required nonzero
    diagonal follows from self-adjointness and the mixed reading. -/
theorem oblique_self (w : rw_marked Q e o f M D P)
    (ab : hs_form Q e o sign A B d) (nd : ¬ SameRow Q d o) :
    FormAdjoint Q e o sign (Oblique Q e o sign A B) (Oblique Q e o sign A B) ↔
      SamePolar Q e o sign A.1 A.2 B.1 B.2 := by
  have ra := (hs_args w ab).1
  have rb := (hs_args w ab).2
  obtain ⟨r,aa⟩ := hs_total w sign ra ra A.2 A.2
  constructor
  · intro adj
    have fixed := oblique_fix w ab nd
    have nr : ¬ SameRow Q r o := by
      intro ro
      obtain ⟨V,h⟩ := oblique_total w (U:=B) ab nd rb
      have copy := h
      obtain ⟨_,_,_,_,_,_,_,ia⟩ := copy
      have va : hs_form Q e o sign V A o :=
        hs_first w ((hs_zero w aa).mp ro) ia.1 ia.2 (am_zero_right w (ad_axis w ia.1))
      have bo := (adj B V A A o h fixed).mp va
      exact nd (hs_unique w ab (hs_swap w bo am_star_zero))
    intro c z
    constructor
    · intro ua
      obtain ⟨V,h⟩ := oblique_total w (U:=(c,z)) ab nd (hs_args w ua).1
      have va := (adj (c,z) V A A o h fixed).mpr ua
      obtain ⟨_,_,_,_,_,ub,id',ia⟩ := h
      obtain ⟨_,ir,_⟩ := am_total w (ad_axis w id') r
      have iz := ((am_zero w ir).mp (hs_unique w (hs_first w aa ia.1 ia.2 ir) va)).resolve_right nr
      exact (hs_zero w ub).mp ((am_zero w id').mpr (.inl iz))
    intro ub
    have h : Oblique Q e o sign A B (c,z) (o,o) :=
      ⟨d,o,o,ab,nd,ub,am_zero_left,am_zero_left,am_zero_left⟩
    exact (adj (c,z) (o,o) A A o h fixed).mp (hs_first w aa am_zero_left am_zero_left am_zero_left)
  intro same
  have nr : ¬ SameRow Q r o := fun z =>
    nd (hs_unique w ab ((same A.1 A.2).mp ((hs_zero w aa).mp z)))
  obtain ⟨i,ni,ia⟩ := (polar_row_iff w ra rb).mp same
  obtain ⟨_,jb,_⟩ := projector_unscale w (Z:=A) (U:=B) ia ni
  have genuine {U V : X × X} (h : Oblique Q e o sign A B U V) :
      Projector Q e o sign A U V := by
    have copy := h
    obtain ⟨_,_,_,_,_,ub,_,ka⟩ := copy
    obtain ⟨a,ua⟩ := hs_total w sign (hs_args w ub).1 ra U.2 A.2
    exact projector_of_pair (Z:=A) (A:=U) (B:=V) w aa nr ua ((oblique_test w h jb a).mp ua) ka
  intro U V W Z t one two
  exact projector_adjoint w (genuine one) (genuine two) t

#print axioms FormAdjoint
#print axioms oblique_test
#print axioms oblique_adjoint
#print axioms oblique_self
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
