import SignedTableReverse
import ReturnArithmeticTables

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

/-- A row of K that always admits the same output singles out the
    unit row of output names. It need not single out one name. -/
def hs_unit (K : X → X → X → Prop) (i : X) := ∃ u, ConstantRow K u i

theorem hs_unit_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) :
    hs_unit K i ↔ SameRow Q e i := by
  constructor
  · rintro ⟨u,h⟩
    exact ac_compact_unique w (ac_unit w (ap_null w (ra_origin w) u)).1 ((first u o i).mp (h o))
  intro ei
  refine ⟨o,?_⟩
  intro x
  obtain ⟨a,p,s⟩ := (ac_unit w (ap_zero w x)).1
  exact (first o x i).mpr ⟨a,p,hs_shift_move w s am_refl ei⟩

theorem hs_scalar_named (w : rw_marked Q e o f M D P) (ei : SameRow Q e i)
    (ra : Aligned Q e a) : ap_value Q e o a i a :=
  ap_compat w (ap_scalar w ra) am_refl ei am_refl

/-- The comparison uses only the two tables, a mark, and the incidence
    relation read from one of the tables. It does not name an origin,
    pairing, product, adjoint, frame, or choice of cube root. -/
def hs_decode (R : X → X → Prop) (e : X) (K L : X → X → X → Prop) (x y a : X) :=
  Aligned R e a ∧ hs_match K L x y a e ∧
    ∃ z b, IntrinsicSum R x x z ∧ IntrinsicSum R a a b ∧ hs_match K L z y b e

theorem hs_value_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v a) : hs_match K L x y u v := by
  apply hs_match_of_cells w first second
  · intro r h
    obtain ⟨_,v',s⟩ := (first x y r).mp h
    exact (first u v r).mpr ⟨a,uv,hs_shift_move w s (ap_unique w v' xy) am_refl⟩
  intro r h
  obtain ⟨_,b,c,v',neg,s,inv⟩ := (second x y r).mp h
  exact (second u v r).mpr ⟨a,b,c,uv,
    (ag_rows w (ap_unique w v' xy) am_refl am_refl).mp neg,s,inv⟩

theorem hs_decode_pair (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ei : SameRow Q e i) : ap_value Q e o x y a ↔ hs_decode Q i K L x y a := by
  have axis := ir_aligned (dc_rows w.1) ei (am_refl (Q := Q) (x := a))
  constructor
  · intro xy
    have g := an_group w
    obtain ⟨z,xz⟩ := g.reversible.toProbeSum.total x x
    obtain ⟨b,ab⟩ := g.reversible.toProbeSum.total a a
    have ae := hs_scalar_named w ei xy.1
    have be := hs_scalar_named w ei (an_sum_axis w xy.1 xy.1 ab)
    exact ⟨axis.mp xy.1,hs_value_cells w first second xy ae,z,b,xz,ab,
      hs_value_cells w first second (ap_add w xy xy xz ab) be⟩
  rintro ⟨ra,h,z,b,xz,ab,k'⟩
  obtain ⟨_,xy,_⟩ := ap_total w x y
  have ae := hs_match_twice w xy xz ab (hs_match_tables first second h)
    (hs_match_tables first second k')
  exact ap_compat w xy am_refl am_refl (ap_unique w ae (hs_scalar_named w ei (axis.mpr ra)))

theorem hs_decode_move (d : Equivalent Q R) :
    hs_decode Q e K L x y a ↔ hs_decode R e K L x y a := by
  have axis := aligned_change d e a
  constructor
  · rintro ⟨ra,h,z,b,xz,ab,t⟩
    exact ⟨axis.mp ra,h,z,b,(d.sum _ _ _).mp xz,(d.sum _ _ _).mp ab,t⟩
  rintro ⟨ra,h,z,b,xz,ab,t⟩
  exact ⟨axis.mpr ra,h,z,b,(d.sum _ _ _).mpr xz,(d.sum _ _ _).mpr ab,t⟩

theorem hs_decode_flip (w : rw_marked Q e o f M D P) :
    hs_decode (po_flip Q o) i K L x y a ↔ hs_decode Q i K L x y a := by
  have axis : Aligned (po_flip Q o) i a ↔ Aligned Q i a := mi_align w.1 (an_map w).1
  have add := (an_flip w).2.2.1
  constructor
  · rintro ⟨ra,h,z,b,xz,ab,t⟩
    exact ⟨axis.mp ra,h,z,b,(add _ _ _).mp xz,(add _ _ _).mp ab,t⟩
  rintro ⟨ra,h,z,b,xz,ab,t⟩
  exact ⟨axis.mpr ra,h,z,b,(add _ _ _).mpr xz,(add _ _ _).mpr ab,t⟩

/-- Both faces give the very same graph on names, including at the
    zero-extended pole. Neither face needs a polarity tag. -/
theorem hs_decode_faces (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ui : hs_unit K i) :
    (ap_value Q e o x y a ↔ hs_decode (Links K) i K L x y a) ∧
    (ap_value Q e o x y a ↔ hs_decode (Links L) i K L x y a) := by
  have h := hs_decode_pair (x := x) (y := y) (a := a) w first second ((hs_unit_iff w first).mp ui)
  have g := h.trans (hs_decode_flip w).symm
  rcases au_pair w first second with ⟨d,t⟩|⟨d,t⟩
  · exact ⟨h.trans (hs_decode_move d),g.trans (hs_decode_move t)⟩
  exact ⟨g.trans (hs_decode_move t),h.trans (hs_decode_move d)⟩

/-- Equality of all pairing propositions, with no identification of
    either unit name, origin, second axis or contact relation required. -/
theorem hs_decode_unique {M' D' P' : X → X → Prop} {e' o' f' : X}
    (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (w' : rw_marked R e' o' f' M' D' P')
    (first' : ∀ x y z, K x y z ↔ ac_compact R e' o' x y z)
    (second' : ∀ x y z, L x y z ↔ ac_partner R e' o' x y z) :
    ap_value Q e o x y a ↔ ap_value R e' o' x y a := by
  have ue := (hs_unit_iff w first).mpr am_refl
  exact (hs_decode_faces w first second ue).1.trans (hs_decode_faces w' first' second' ue).1.symm

#print axioms hs_unit
#print axioms hs_unit_iff
#print axioms hs_scalar_named
#print axioms hs_decode
#print axioms hs_value_cells
#print axioms hs_decode_pair
#print axioms hs_decode_move
#print axioms hs_decode_flip
#print axioms hs_decode_faces
#print axioms hs_decode_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
