import RHGaugeHom

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a i u v x y : X}
variable {K L : X → X → X → Prop} {sign : Bool}
variable {H G : X → X → Prop} {U V : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Transport by the two actual restrictions of a homogeneous motion.
    For each x = H(a), the transformed arrow takes the transformed
    line input to the transformed complementary output. -/
def GaugeHomMove (Q : X → X → Prop) (o : X) (R : (X × X) → (X × X) → Prop)
    (H G : X → X → Prop) :=
  ∀ a x U V, H a x → R (a,o) U → R (o,x) V →
    SameRow Q U.2 o ∧ SameRow Q V.1 o ∧ G U.1 V.2

theorem gauge_hom_line (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (hit : ChartLift Q e o R o o i) (ra : Aligned Q e a) (au : R (a,o) U) :
    am_mul Q e o i a U.1 ∧ SameRow Q U.2 o := by
  have ia := fixed_carrier (A:=(a,o)) w law hit (fixed_phase w law all hit).1 ra au
  obtain ⟨_,J,base,_,io⟩ := hit
  have step : hs_smul Q e o a (e,o) (a,o) := ⟨am_one_right w ra,am_zero_right w ra⟩
  have out := (hs_preserving_rigid w law all).2.2.2 (e,o) (a,o) J U a a am_unit base au am_refl step
  exact ⟨ia,(am_zero w out.2).mpr (.inr ((am_zero w io).mpr (.inr am_refl)))⟩

/-- Subtract the image of the base lift from the image of (1,x).
    The multiplier of the resulting plane action is the same unit
    that acts on the line. -/
theorem gauge_hom_plane (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (hit : ChartLift Q e o R o o i) (xy : ChartPart Q e o R x y) (xv : R (o,x) V) :
    SameRow Q V.1 o ∧ am_mul Q e o i y V.2 := by
  obtain ⟨unit,_,same⟩ := fixed_phase w law all hit
  have iv := fixed_carrier (A:=(o,x)) w law hit unit (am_null w) xv
  obtain ⟨k,g⟩ := xy
  have ki := same x y k g
  obtain ⟨_,W,xw,_,ky⟩ := g
  obtain ⟨_,J,base,_,io⟩ := hit
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have add := (hs_preserving_rigid w law all).2.2.1 (e,o) (o,x) (e,x) J V W am_unit
    (am_null w) base xv xw (zero e).2 (zero x).1
  have blank := (am_zero w io).mpr (.inr am_refl)
  have eq := (an_group w).single ((ag_rows w blank am_refl am_refl).mp add.2) (zero V.2).1
  exact ⟨(am_zero w iv).mpr (.inr am_refl),am_move w ky ki am_refl eq⟩

/-- Evaluating at the unit intertwines the two actions in both directions.
    The line multiplier cancels even for a nontrivial homogeneous lift. -/
theorem gauge_hom_transport (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (fixed : ChartPart Q e o R o o) (h : GaugeHom Q e o H) (g : GaugeHom Q e o G)
    (hu : H e u) (gv : G e v) :
    ChartPart Q e o R u v ↔ GaugeHomMove Q o R H G := by
  have act := fixed_action w k l law all fixed
  obtain ⟨i,hit⟩ := fixed
  constructor
  · intro uv a x U V hx au xv
    obtain ⟨y,xy⟩ := act.total x
    obtain ⟨ia,blank⟩ := gauge_hom_line w law all hit (h.2.1 a x hx) au
    obtain ⟨zero,iy⟩ := gauge_hom_plane w law all hit xy xv
    have ax := (gauge_hom_at w h hu a x).mp hx
    have ay := (hs_action_linear w k l act).2.2.2 uv xy ax
    exact ⟨blank,zero,(gauge_hom_at w g gv _ _).mpr (am_compose w ia ay iy)⟩
  intro move
  obtain ⟨y,uy⟩ := act.total u
  obtain ⟨V,uv⟩ := all (o,u) (am_null w)
  have iy := (gauge_hom_plane w law all hit uy uv).2
  obtain ⟨ni,U,base,scale⟩ := hit
  have prod := (gauge_hom_at w g gv _ _).mp (move e u U V hu base uv).2.2
  have iv := am_move w prod (am_rev (lift_first w scale)) am_refl am_refl
  exact chart_names w uy ((am_cancel w ni iy iv).mpr am_refl)

/-- Every motion fixing the base line acts on every linear map,
    uniquely up to pointwise equivalence of graphs. -/
theorem gauge_hom_action (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (fixed : ChartPart Q e o R o o) (h : GaugeHom Q e o H) :
    ∃ G, GaugeHom Q e o G ∧ GaugeHomMove Q o R H G ∧
      ∀ J, GaugeHom Q e o J → (GaugeHomMove Q o R H J ↔ Equivalent G J) := by
  have act := fixed_action w k l law all fixed
  obtain ⟨u,hu⟩ := h.1 e am_unit
  obtain ⟨v,uv⟩ := act.total u
  let T := fun a y => am_mul Q e o a v y
  have t : GaugeHom Q e o T := gauge_hom_graph (u:=v) w (fun _ _ => Iff.rfl)
  refine ⟨T,t,(gauge_hom_transport w k l law all fixed h t hu am_one_left).mp uv,?_⟩
  intro J j
  constructor
  · intro move
    obtain ⟨z,jz⟩ := j.1 e am_unit
    have uz := (gauge_hom_transport w k l law all fixed h j hu jz).mpr move
    have eq := (hs_action_linear w k l act).2.1 uv uz
    exact fun a x => ((gauge_hom_equal w).mpr eq a x).trans (gauge_hom_at w j jz a x).symm
  intro eq
  exact (gauge_hom_transport w k l law all fixed h j hu ((eq e v).mp am_one_left)).mp uv

theorem gauge_hom_stabilizer (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (T : X → X → Prop) :
    TableAction K T ↔ ∃ R, hs_defined Q e R ∧ (∀ sign, hs_preserves Q e o sign R) ∧
      Equivalent T (ChartPart Q e o R) ∧
      ∀ H G u v, GaugeHom Q e o H → GaugeHom Q e o G → H e u → G e v →
        (T u v ↔ GaugeHomMove Q o R H G) := by
  constructor
  · intro act
    obtain ⟨R,all,law,fixed,eq⟩ := (lift_table_iff w k l true T).mp act
    exact ⟨R,all,(dual_stabilizer w law all).mp fixed,eq,fun _ _ _ _ h g hu gv =>
      (eq _ _).trans (gauge_hom_transport w k l law all fixed h g hu gv)⟩
  rintro ⟨R,all,both,eq,_⟩
  exact (lift_table_iff w k l true T).mpr ⟨R,all,both true,dual_fixed w all both,eq⟩

#print axioms GaugeHomMove
#print axioms gauge_hom_line
#print axioms gauge_hom_plane
#print axioms gauge_hom_transport
#print axioms gauge_hom_action
#print axioms gauge_hom_stabilizer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
