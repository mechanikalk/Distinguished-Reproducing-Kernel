import SignedDecoder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

/-- Read the conjugate of an axis value from the reversed entry. -/
theorem hs_pair_star (w : rw_marked Q e o f M D P) (ei : SameRow Q e i) :
    am_star Q e o a b ↔ ap_value Q e o a i a ∧ ap_value Q e o i a b := by
  constructor
  · intro ab
    have ae := hs_scalar_named w ei (am_star_axis w ab)
    exact ⟨ae,ap_swap w ae ab⟩
  exact fun h => ah_symmetric w h.1 h.2

theorem hs_pair_product (w : rw_marked Q e o f M D P)
    (bd : am_star Q e o b d) (ab : am_mul Q e o a b c) : ap_value Q e o a d c :=
  ah_right w (ap_scalar w (ad_axis w ab)) (am_star_rev w bd)
    (am_one_right w (am_star_axis w (am_star_rev w bd))) ab

/-- Reconstruct the action on a point by testing against every direction.
    The agreement test in the converse only needs the two candidate images. -/
theorem hs_pair_action (w : rw_marked Q e o f M D P)
    (ei : SameRow Q e i) {H : X → X → X → Prop} (read : ∀ x y a, ap_value Q e o x y a ↔ H x y a) :
    am_mul Q e o a x y ↔ H a i a ∧
      ∀ t, ∃ b d c, H x t b ∧ H i b d ∧ H a d c ∧ H y t c := by
  constructor
  · intro xy
    have ra := ad_axis w xy
    refine ⟨(read _ _ _).mp (hs_scalar_named w ei ra),?_⟩
    intro t
    obtain ⟨b,xt,_⟩ := ap_total w x t
    obtain ⟨d,_,bd,_⟩ := am_star_total w xt.1
    obtain ⟨c,ab,_⟩ := am_total w ra b
    exact ⟨b,d,c,(read _ _ _).mp xt,(read _ _ _).mp ((hs_pair_star w ei).mp bd).2,
      (read _ _ _).mp (hs_pair_product w bd ab),(read _ _ _).mp (ap_linear w xt xy ab)⟩
  rintro ⟨ae,h⟩
  have ra := ((read _ _ _).mpr ae).1
  obtain ⟨u,xu,_⟩ := am_total w ra x
  have agree (t : X) : ∃ c, ap_value Q e o u t c ∧ ap_value Q e o y t c := by
    obtain ⟨b,d,c,xt,eb,ad,yt⟩ := h t
    have p := (read _ _ _).mpr xt
    have bd := ah_symmetric w (hs_scalar_named w ei p.1) ((read _ _ _).mpr eb)
    obtain ⟨_,ab,_⟩ := am_total w ra b
    have eq := ap_unique w (hs_pair_product w bd ab) ((read _ _ _).mpr ad)
    exact ⟨c,ap_linear w p xu (am_move w ab am_refl am_refl eq),(read _ _ _).mpr yt⟩
  obtain ⟨_,uu,yu⟩ := agree u
  obtain ⟨_,uy,yy⟩ := agree y
  exact am_move w xu am_refl am_refl (hs_probe_identify w uu yu uy yy)

/-- Addition can be read on either incidence relation. -/
theorem hs_sums_faces (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (IntrinsicSum Q x y z ↔ IntrinsicSum (Links K) x y z) ∧
    (IntrinsicSum Q x y z ↔ IntrinsicSum (Links L) x y z) := by
  have back := ((an_flip w).2.2.1 x y z).symm
  rcases au_pair w first second with ⟨d,t⟩|⟨d,t⟩
  · exact ⟨d.sum x y z,back.trans (t.sum x y z)⟩
  exact ⟨back.trans (t.sum x y z),d.sum x y z⟩

theorem hs_decoded_star (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ui : hs_unit K i) :
    am_star Q e o a b ↔ hs_decode (Links K) i K L a i a ∧ hs_decode (Links K) i K L i a b := by
  have left := (hs_decode_faces (x := a) (y := i) (a := a) w first second ui).1
  have right := (hs_decode_faces (x := i) (y := a) (a := b) w first second ui).1
  exact (hs_pair_star w ((hs_unit_iff w first).mp ui)).trans
    ⟨fun h => ⟨left.mp h.1,right.mp h.2⟩,fun h => ⟨left.mpr h.1,right.mpr h.2⟩⟩

theorem hs_decoded_action (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ui : hs_unit K i) :
    am_mul Q e o a x y ↔ hs_decode (Links K) i K L a i a ∧
      ∀ t, ∃ b d c, hs_decode (Links K) i K L x t b ∧ hs_decode (Links K) i K L i b d ∧
        hs_decode (Links K) i K L a d c ∧ hs_decode (Links K) i K L y t c :=
  hs_pair_action w ((hs_unit_iff w first).mp ui) (H := hs_decode (Links K) i K L) (fun _ _ _ => (hs_decode_faces w first second ui).1)

/-- The same two tables give the same arithmetic graphs even
    across different presentations of the input geometry. -/
theorem hs_arithmetic_unique {M' D' P' : X → X → Prop} {e' o' f' : X}
    (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (w' : rw_marked R e' o' f' M' D' P')
    (first' : ∀ x y z, K x y z ↔ ac_compact R e' o' x y z)
    (second' : ∀ x y z, L x y z ↔ ac_partner R e' o' x y z) :
    SameRow Q e e' ∧ SameRow Q o o' ∧
    (∀ x y z, IntrinsicSum Q x y z ↔ IntrinsicSum R x y z) ∧
    (∀ a b, am_star Q e o a b ↔ am_star R e' o' a b) ∧
    (∀ a x y, am_mul Q e o a x y ↔ am_mul R e' o' a x y) ∧
    (∀ x y a, ap_value Q e o x y a ↔ ap_value R e' o' x y a) := by
  have unit := (hs_unit_iff w' first').mpr am_refl
  have sums (x y z : X) : IntrinsicSum Q x y z ↔ IntrinsicSum R x y z :=
    (hs_sums_faces w first second).1.trans (hs_sums_faces w' first' second').1.symm
  have g := an_group w
  have idem := (sums o' o' o').mpr (((an_group w').reversible.toProbeSum.zero (ra_origin w') o').2)
  have oo := g.cancel (g.reversible.toProbeSum.zero g.origin o').2 idem am_refl
  exact ⟨(hs_unit_iff w first).mp unit,oo,sums,
   fun _ _ => (hs_decoded_star w first second unit).trans (hs_decoded_star w' first' second' unit).symm,
   fun _ _ _ => (hs_decoded_action w first second unit).trans (hs_decoded_action w' first' second' unit).symm,
   fun _ _ _ => hs_decode_unique w first second w' first' second'⟩

#print axioms hs_pair_star
#print axioms hs_pair_product
#print axioms hs_pair_action
#print axioms hs_sums_faces
#print axioms hs_decoded_star
#print axioms hs_decoded_action
#print axioms hs_arithmetic_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
