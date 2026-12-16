import SignedMotionReturn
import SignedOneTable
import SignedTableReverse
import SignedQuarter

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
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}
variable {sign : Bool} {a' b' c' d' i' j' k' l' u' v' x' y' z' : X}

/-- A reversal of one table whose square is the half turn selected by
    that table. The conditions use neither perpendicularity nor a field. -/
def hs_reversing_turn (K : X → X → X → Prop) (R : X → X → Prop) :=
  (∀ x, ∃ u, R x u) ∧ (∀ u, ∃ x, R x u) ∧
  (∀ x y u v, R x u → R y v → ∃ a, K x y a ∧ K v u a) ∧
  ∀ x u v, R x u → R u v → hs_half K x v

/-- A reversing quarter turn forces perpendicularity. The two readings
    of (x,u) and (v,u) agree by reversal and add to zero by the cycle. -/
theorem hs_turn_forces_zero (w : rw_marked Q e o f M D P)
    (xv : IntrinsicSum Q x v o)
    (flip : ∀ a, ap_value Q e o x u a ↔ ap_value Q e o v u a) :
    ap_value Q e o x u o := by
  obtain ⟨a,p,_⟩ := ap_total w x u
  obtain ⟨c,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  have co := ap_unique w (ap_add w p ((flip a).mp p) xv aa) (ap_zero w u)
  rcases ro_cases w a with ao|na
  · exact ap_compat w p am_refl am_refl ao
  obtain ⟨b,ba⟩ := ap_divide w p.1 am_unit na
  have sum := (ag_rows w am_refl am_refl co).mp aa
  exact (an_not_two w (ag_distrib w sum ba ba (am_zero_right w (ad_axis w ba)))).elim

theorem hs_turn_quiet (w : rw_marked Q e o f M D P) (nx : ¬ Origin Q x)
    (p : ap_value Q e o x u o) (line : Aligned Q y x) : ¬ Q y u := by
  intro yu
  obtain ⟨H,J,h,yx⟩ := rsl_orbit w (fun z => z u yu) nx line
  obtain ⟨b,eb⟩ := h.1.1 e
  have by' : am_mul Q e o b y x := am_of h eb yx
  obtain ⟨a,ya,_⟩ := ap_total w y u
  obtain ⟨c,ba,_⟩ := am_total w (ad_axis w by') a
  have co := ap_unique w (ap_linear w ya by' ba) p
  rcases (am_zero w ba).mp co with bo|ao
  · exact nx ((am_is_zero w).mpr ((am_zero w by').mpr (.inl bo)))
  exact ra_origin w e ((ao e).mp ((ap_contact ya).mp yu))

theorem hs_turn_forces_motion (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u) (onto : ∀ u, ∃ x, R x u)
    (hits : ∀ {x y u v}, R x u → R y v → hs_match K L x y v u)
    (half : ∀ x u v, R x u → R u v → hs_half K x v) : hs_perp_motion Q R := by
  have law : hs_reversal Q e o true (hs_extend Q e (am_star Q e o) R) := hs_table_reversal w first second all hits true
  have lift {x u : X} (xu : R x u) : hs_extend Q e (am_star Q e o) R (o,x) (o,u) :=
    ⟨am_null w,am_star_zero,xu⟩
  have flip {x y u v : X} (xu : R x u) (yv : R y v) (a : X) :
      ap_value Q e o x y a ↔ ap_value Q e o v u a :=
    (hs_plane w).symm.trans ((law (lift xu) (lift yv) a).trans (hs_plane w))
  have bridge : Bridge Q Q R := by
    refine ⟨all,onto,?_⟩
    intro x y u v xu yv
    obtain ⟨a,p,_⟩ := ap_total w x y
    exact (ap_contact p).trans ((ap_contact ((flip xu yv a).mp p)).symm.trans
      ⟨w.1 v u,w.1 u v⟩)
  refine ⟨bridge,?_⟩
  intro x u xu y line yu
  obtain ⟨v,uv⟩ := all u
  have xv := (hs_group_opposite w first second x v).mp (half x u v xu uv)
  have zero := hs_turn_forces_zero w xv (flip xu uv)
  have nx : ¬ Origin Q x := fun z => (bridge.origin xu).mp z y (w.1 _ _ yu)
  exact hs_turn_quiet w nx zero line yu

/-- The perpendicular contact motions are recovered from either table
    separately by simultaneous order reversal and the square condition. -/
theorem hs_motion_from_tables (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (R : X → X → Prop) :
    (hs_perp_motion Q R ↔ hs_reversing_turn K R) ∧
    (hs_perp_motion Q R ↔ hs_reversing_turn L R) := by
  have sol : rax_solution Q e K L :=
    rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  have hits {x y u v : X} (h : hs_perp_motion Q R) (xu : R x u) (yv : R y v) :
      hs_match K L x y v u :=
    hs_match_of_cells w first second
      (fun r => (hs_motion_tables w first second (z := r) h xu yv).1.mp)
      (fun r => (hs_motion_tables w first second (z := r) h xu yv).2.mp)
  have half {x u v : X} (h : hs_perp_motion Q R) (xu : R x u) (uv : R u v) : hs_half K x v :=
    (hs_group_opposite w first second x v).mpr (hs_motion_twice w h xu uv)
  constructor
  · constructor
    · intro h
      exact ⟨h.1.left,h.1.right,fun _ _ _ _ p q => (hits h p q).1,fun _ _ _ => half h⟩
    rintro ⟨all,onto,test,turn⟩
    exact hs_turn_forces_motion w first second all onto
      (hs_reverse_from_one w first second all (.inl (fun p q => test _ _ _ _ p q))) turn
  constructor
  · intro h
    exact ⟨h.1.left,h.1.right,fun _ _ _ _ p q => (hits h p q).2,
      fun x _ v p q => (hs_half_both sol x v).mp (half h p q)⟩
  rintro ⟨all,onto,test,turn⟩
  exact hs_turn_forces_motion w first second all onto
    (hs_reverse_from_one w first second all (.inr (fun p q => test _ _ _ _ p q)))
    (fun x u v p q => (hs_half_both sol x v).mpr (turn x u v p q))

/-- The central and reversing quarter turns have the same square.
    Interchanging their order changes the output by that half turn. -/
theorem hs_turn_anticommute (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (central : TableSelected K S) (reverse : hs_reversing_turn K R)
    (xy : S x y) (yv : R y v) (xu : R x u) (uz : S u z) :
    hs_half K z v := by
  have h := (hs_motion_from_tables w first second R).1.mpr reverse
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,ii,graph⟩ := (hs_selected_iff w first second en S).mp central
  obtain ⟨j,_,ij,_⟩ := am_star_total w (ad_axis w ii)
  have ju := hs_motion_scale w h xu yv ij ((graph x y).mp xy)
  have sum := ad_right w (an_group w) (an_skew w en ii ij) ((graph u z).mp uz) ju am_zero_left
  exact (hs_group_opposite w first second z v).mpr sum

/-- The bilinear pairing with the reversing turn in the second
    slot is skew. The turn itself conjugates scalars. -/
theorem hs_motion_alternating (w : rw_marked Q e o f M D P)
    (h : hs_perp_motion Q R) (xu : R x u) (yv : R y v)
    (p : ap_value Q e o x v a) (q : ap_value Q e o y u b) :
    IntrinsicSum Q a b o := by
  obtain ⟨t,vt⟩ := h.1.left v
  have tu := (hs_motion_pair w h xu vt).mp p
  have ty := an_swap w (hs_motion_twice w h yv vt)
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have co := ap_unique w (ap_add w tu q ty ab) (ap_zero w u)
  exact (ag_rows w am_refl am_refl co).mp ab

#print axioms hs_reversing_turn
#print axioms hs_turn_forces_zero
#print axioms hs_turn_quiet
#print axioms hs_turn_forces_motion
#print axioms hs_motion_from_tables
#print axioms hs_turn_anticommute
#print axioms hs_motion_alternating
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
