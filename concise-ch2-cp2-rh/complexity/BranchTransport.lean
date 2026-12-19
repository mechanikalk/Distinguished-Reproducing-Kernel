import BranchConsensus

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {p q r i j : X}

/-- The same factor transports an arbitrary ordered pairing when both
    arguments are moved by the same action. -/
theorem branch_pair_move (w : rw_marked Q e o f M D P)
    (aa : ap_value Q e o a a b) (ax : am_mul Q e o a x u) (ay : am_mul Q e o a y v)
    (xy : ap_value Q e o x y p) (uv : ap_value Q e o u v q) :
    am_mul Q e o b p q := by
  obtain ⟨c,hc,ac,_⟩ := am_star_total w (ad_axis w ax)
  have cb := aq_comm w (branch_axis_pair w ac aa) hc
  obtain ⟨l,al,_⟩ := am_total w (ad_axis w ax) p
  obtain ⟨m,cm,_⟩ := am_total w hc l
  have read := ah_right w (ap_linear w xy ax al) ac ay (aq_comm w cm (am_closed w al xy.1))
  exact am_move w (am_compose w cb al cm) am_refl am_refl (ap_unique w read uv)

/-- The product with the transpose realizes the measured scalar at the
    unit. It has an actual diagonal contact. -/
theorem branch_diag_row (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (ex : ∀ i, R e i ↔ Q x i) (xx : ap_value Q e o x x p) :
    let B := ReadThrough Q R (fun i j => R j i)
    SameViews Q B ∧ (∃ z, B z z) ∧ ∀ i, B e i ↔ Q p i := by
  intro B
  obtain ⟨y,hy,xy,_⟩ := am_star_total w (branch_action w ee r ex).1
  obtain ⟨s,ey⟩ := branch_transpose w r ex xy
  have ep := branch_product w s ex ey (aq_comm w (branch_axis_pair w xy xx) hy)
  have b := views_product w.1 r s
  exact ⟨b,(branch_hit w ee b ep).mpr (ro_diag w xx),ep⟩

/-- Transport of all ordered pairings forces the whole table, since
    the unit already supplies the scale. Both orders of the product
    with the transpose realize this table. -/
theorem branch_transport (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let flip := fun (A : X → X → Prop) i j => A j i
    let diag := fun A => ReadThrough Q A (flip A)
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let carries := fun A B => ∀ x y u v p q,
      move A x u → move A y v → ap_value Q e o x y p → ap_value Q e o u v q → move B p q
    ∀ R, SameViews Q R →
      pos (diag R) ∧ SameViews Q (flip R) ∧ equal (diag R) (diag (flip R)) ∧
      (∀ x, move R e x → ∀ p, move (diag R) e p ↔ ap_value Q e o x x p) ∧
      ∀ S, SameViews Q S → (carries R S ↔ equal (diag R) S) := by
  intro equal move flip diag pos carries R r
  obtain ⟨a,ea,act⟩ := branch_scale w r
  obtain ⟨p,aa,_⟩ := ap_total w a a
  obtain ⟨s,h,ep⟩ := branch_diag_row w ee r ea aa
  obtain ⟨b,_,ab,_⟩ := am_star_total w (branch_action w ee r ea).1
  obtain ⟨f,eb⟩ := branch_transpose w r ea ab
  have rev : move (diag (flip R)) e p := branch_product w r eb ea (branch_axis_pair w ab aa)
  have same := (branch_same_scale w s (views_product w.1 f r) ep rev).mpr am_refl
  refine ⟨⟨s,h⟩,f,same,?_,?_⟩
  · intro x ex c
    have ax : SameRow Q a x := fun k => (ea k).symm.trans (ex k)
    refine ⟨fun ec => ap_compat w aa ax ax (fun k => (ep k).symm.trans (ec k)),?_⟩
    intro xx k
    exact (ep k).trans (ap_unique w (ap_compat w aa ax ax am_refl) xx k)
  intro S t
  constructor
  · intro test
    have val := test e e a a e p ea ea (ap_scalar w am_unit) aa
    exact (branch_same_scale w s t ep val).mpr am_refl
  intro same x y u v l m xu yv xl um
  have rule := (branch_action w ee s ep).2.2
  have value := branch_pair_move w aa ((act x u).mp xu) ((act y v).mp yv) xl um
  exact fun k => (same l k).symm.trans ((rule l m).mpr value k)

#print axioms branch_pair_move
#print axioms branch_diag_row
#print axioms branch_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
