import RHReadLaws
import RHAxis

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
variable {A B C E F G H I J S T U V W Y Z : X}

variable {R R' R'' : X → X → Prop}

/-- One contact of the original relation survives the two actions. -/
def Survives (Q R R' : X → X → Prop) : Prop :=
  ∃ x y u v, Q x y ∧ R x u ∧ R' y v ∧ Q u v

theorem contact_exists (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    ∃ x, Q x e := by
  obtain ⟨_,m,_,_,_,_,_,_,step,_⟩ := ls_fixed.mp (rw_restore w pin)
  obtain ⟨x,xo⟩ := m.2.1 o
  exact ⟨x,((step x o xo).resolve_left (fun p => p.elim (fun t h => (ra_origin w) t h.2))).1⟩

/-- Every nonzero scalar already gives a motion of lines. -/
theorem scalar_line (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (na : ¬ SameRow Q a o) (graph : ∀ x y, R x y ↔ am_mul Q e o a x y) :
    LineMotion Q R := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,xy,_⟩ := am_total w ra x
    exact ⟨y,(graph _ _).mpr xy⟩
  · intro y
    obtain ⟨_,_,p,ei⟩ := (ra_axis w ra).resolve_left na
    obtain ⟨x,xy⟩ := p.1.2.1 y
    exact ⟨x,(graph _ _).mpr (am_of p ei xy)⟩
  intro x y xy
  obtain ⟨_,_,p,_,u⟩ := ((graph _ _).mp xy).resolve_left (fun z => na z.1)
  exact p.1.2.2 u

/-- The contact coordinate is the same nonzero scalar for every incident pair.
    Cancellation at this one value determines the whole mixed multiplier. -/
theorem contact_force (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (bd : am_star Q e o b d) (xu : am_mul Q e o a x u) (yv : am_mul Q e o b y v)
    (qx : Q x y) (qu : Q u v) : am_mul Q e o d a e := by
  obtain ⟨_,_,_,axis,_⟩ := ls_fixed.mp (rw_restore w pin)
  have rd := am_star_axis w (am_star_rev w bd)
  obtain ⟨r,xy,_⟩ := ap_total w x y
  obtain ⟨l,al,_⟩ := am_total w (ad_axis w xu) r
  obtain ⟨j,dj,_⟩ := am_total w rd l
  have uv := aq_second w (ap_linear w xy xu al) bd yv dj
  have re := (ap_contact xy).mp qx
  have je := (ap_contact uv).mp qu
  have jr := sgl_project axis je re (rw_exact pin uv.1) (rw_exact pin xy.1)
  have nr : ¬ SameRow Q r o := fun z => (ra_origin w) e ((z e).mp re)
  obtain ⟨m,da,_⟩ := am_total w rd a
  have mj := am_compose w da al dj
  have me := (am_cancel w nr (aq_comm w mj xy.1) (am_one_right w xy.1)).mpr jr
  exact am_move w da am_refl am_refl me

/-- With the forced multiplier the pairing itself is invariant. -/
theorem contact_pairing (w : rw_marked Q e o f M D P)
    (bd : am_star Q e o b d) (da : am_mul Q e o d a e)
    (xu : am_mul Q e o a x u) (yv : am_mul Q e o b y v)
    (xy : ap_value Q e o x y r) : ap_value Q e o u v r := by
  obtain ⟨l,al,_⟩ := am_total w (ad_axis w xu) r
  obtain ⟨j,dj,_⟩ := am_total w (ad_axis w da) l
  have jr := am_congr w (am_compose w da al dj) am_one_left am_refl am_refl
  exact ap_compat w (aq_second w (ap_linear w xy xu al) bd yv dj) am_refl am_refl jr

/-- The same output label in each direction, including the poles. -/
theorem contact_tables (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (bd : am_star Q e o b d) (da : am_mul Q e o d a e)
    (xu : am_mul Q e o a x u) (yv : am_mul Q e o b y v) :
    (Q x y ↔ Q u v) ∧ (∀ z, K x y z ↔ K u v z) ∧ ∀ z, L x y z ↔ L u v z := by
  obtain ⟨r,xy,_⟩ := ap_total w x y
  have uv := contact_pairing w bd da xu yv xy
  have same : ∀ j, ap_value Q e o x y j ↔ ap_value Q e o u v j :=
    fun _ => ⟨fun p => contact_pairing w bd da xu yv p,
      fun p => ap_compat w xy am_refl am_refl (ap_unique w uv p)⟩
  refine ⟨(ap_contact xy).trans (ap_contact uv).symm,?_,?_⟩
  · intro z
    apply (k' _ _ _).trans
    apply Iff.trans _ (k' _ _ _).symm
    exact ⟨fun ⟨j,p,g⟩ => ⟨j,(same _).mp p,g⟩,fun ⟨j,p,g⟩ => ⟨j,(same _).mpr p,g⟩⟩
  intro z
  apply (l' _ _ _).trans
  apply Iff.trans _ (l' _ _ _).symm
  exact ⟨fun ⟨j,l,s,p,g⟩ => ⟨j,l,s,(same _).mp p,g⟩,fun ⟨j,l,s,p,g⟩ => ⟨j,l,s,(same _).mpr p,g⟩⟩

#print axioms contact_exists
#print axioms scalar_line
#print axioms contact_force
#print axioms contact_pairing
#print axioms contact_tables
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
