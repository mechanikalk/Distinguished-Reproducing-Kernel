import SignedPerpMotion
import SignedFrameData
import SignedOpposites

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

/-- Pull the second input of the original contact predicate through
    the motion. Surjectivity and contact preservation recover the other
    sections, including for relations with several names per image. -/
theorem hs_motion_sections (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R) :
    ∃ S, hs_sections Q S ∧ (∃ i j, S i j) ∧
      (∀ {y v}, R y v → ∀ x, S x y ↔ Q x v) ∧
      (∀ {x u}, R x u → ∀ y, S u y ↔ Q x y) := by
  rcases ag_classify w e with blank|⟨k,ek⟩
  · exact (am_one_live w ((am_is_zero w).mp blank)).elim
  exact hs_alt_sections w.1 ek h

/-- Moving a scalar between the two slots leaves each contact test
    unchanged. No adjoint is needed until the test is read back in Q. -/
theorem hs_section_balance (w : rw_marked Q e o f M D P) (s : hs_sections Q S)
    (ax : am_mul Q e o a x u) (ay : am_mul Q e o a y v) : S u y ↔ S x v := by
  obtain ⟨b,p⟩ := wa_total w x y
  obtain ⟨c,ac,_⟩ := am_total w (ad_axis w ax) b
  obtain ⟨_,_,read⟩ := hs_section_scalar w s
  exact (read (wa_scale w p ax ac)).trans (read (raq_scale_two w p ay ac)).symm

/-- Every perpendicular contact symmetry, regardless of the chosen
    direction representatives, intertwines a scalar with its adjoint. -/
theorem hs_motion_scale (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R)
    (xu : R x u) (yv : R y v) (ab : am_star Q e o a b)
    (ax : am_mul Q e o a x y) : am_mul Q e o b u v := by
  obtain ⟨S,s,_,col,_⟩ := hs_motion_sections w h
  obtain ⟨t,bt,_⟩ := am_total w (am_star_axis w (am_star_rev w ab)) u
  apply am_move w bt am_refl am_refl
  intro k
  obtain ⟨l,ak,_⟩ := am_total w (ad_axis w ax) k
  have eq := (am_adjoint w ab ak bt).symm.trans ((col xu l).symm.trans
    ((hs_section_balance w s ak ax).trans (col yv k)))
  exact ⟨fun p => w.1 _ _ (eq.mp (w.1 _ _ p)),fun p => w.1 _ _ (eq.mpr (w.1 _ _ p))⟩

/-- Perpendicular contact symmetries reverse the recovered pairing. -/
theorem hs_motion_pair (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R)
    (xu : R x u) (yv : R y v) : ap_value Q e o x y a ↔ ap_value Q e o v u a := by
  have go {a : X} (p : ap_value Q e o x y a) : ap_value Q e o v u a := by
    refine ⟨p.1,?_⟩
    intro t b tu
    obtain ⟨l,_,tl,_,_⟩ := am_star_total w (ad_axis w tu)
    obtain ⟨k,tk,_⟩ := am_total w (ad_axis w tu) y
    obtain ⟨m,km⟩ := h.1.left k
    have lv := hs_motion_scale w h yv km tl tk
    exact (am_adjoint w (am_star_rev w tl) lv tu).symm.trans
      ((h.1.edge km xu).symm.trans ((Iff.intro (w.1 k x) (w.1 x k)).trans (p.2 tk)))
  refine ⟨go,?_⟩
  intro p
  obtain ⟨b,q,_⟩ := ap_total w x y
  exact ap_compat w q am_refl am_refl (ap_unique w (go q) p)

/-- The square of every such symmetry is negation on rows. -/
theorem hs_motion_twice (w : rw_marked Q e o f M D P) (h : hs_perp_motion Q R)
    (xu : R x u) (uv : R u v) : IntrinsicSum Q x v o := by
  obtain ⟨S,s,_,col,row⟩ := hs_motion_sections w h
  obtain ⟨_,_,read⟩ := hs_section_scalar w s
  obtain ⟨z,xz,_⟩ := (an_group w).inverse x
  have zv : SameRow Q z v := by
    intro k
    obtain ⟨l,kl,_⟩ := (an_group w).inverse k
    obtain ⟨a,p,_⟩ := ap_total w z k
    have same := (ap_contact p).trans (ap_contact (hs_two_negatives w (an_swap w xz) kl p)).symm
    obtain ⟨b,g⟩ := wa_total w k u
    obtain ⟨c,bc,_⟩ := (an_group w).inverse b
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    have q := raq_scale_two w (wa_flip w g bc) ((an_left w en).mpr kl)
      ((an_left w en).mpr (an_swap w bc))
    have back := (read q).trans (read g).symm
    exact same.trans ((row xu l).symm.trans (back.trans
      ((col uv k).trans ⟨w.1 k v,w.1 v k⟩)))
  exact (ag_rows w am_refl zv am_refl).mp xz

/-- Both output tables are reproduced with the index order reversed. -/
theorem hs_motion_tables (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (h : hs_perp_motion Q R) (xu : R x u) (yv : R y v) :
    (K x y z ↔ K v u z) ∧ (L x y z ↔ L v u z) := by
  have flip (a : X) : ap_value Q e o x y a ↔ ap_value Q e o v u a := hs_motion_pair w h xu yv
  constructor
  · refine (first x y z).trans (Iff.trans ?_ (first v u z).symm)
    exact ⟨fun ⟨a,p,t⟩ => ⟨a,(flip a).mp p,t⟩,fun ⟨a,p,t⟩ => ⟨a,(flip a).mpr p,t⟩⟩
  refine (second x y z).trans (Iff.trans ?_ (second v u z).symm)
  exact ⟨fun ⟨a,b,c,p,t⟩ => ⟨a,b,c,(flip a).mp p,t⟩,fun ⟨a,b,c,p,t⟩ => ⟨a,b,c,(flip a).mpr p,t⟩⟩

#print axioms hs_motion_sections
#print axioms hs_section_balance
#print axioms hs_motion_scale
#print axioms hs_motion_pair
#print axioms hs_motion_twice
#print axioms hs_motion_tables
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
