import FrameEvent

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
variable {F X : Type} [Fld F] {G : X → X → F} {q : X → X} {u v x y : X} {a b c t : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {K : X → X → X → Prop} {e f o : X}

open NativeIncidencePlane (Origin Radial Same)
variable {P : X → X → Prop} {k w z : X}

open PhaseGrowth FrameBridge
open Probes (Entries)
variable {B : X → Pt F}

open NativeIncidencePlane (Plus Times)

theorem axis_bridge (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) :
    Bridge (Links K) Q (fun x p => (G x e,G x f)=p) := by
  obtain ⟨_,_,_,onto,gram,_⟩ := marked_chart r link her span
  refine ⟨fun _ => ⟨_,rfl⟩,onto,?_⟩
  rintro x y _ _ rfl rfl
  refine (RayCycle.compact_link r).symm.trans ((link x y).trans ?_)
  unfold Q
  rw [gram]

theorem axis_code (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) :
    (∀ a : F, ∃ x : X, Radial (Links K) e x ∧ G x e=a) ∧
    (∀ x, Radial (Links K) e x ↔ G x f=𝟘) ∧
    (∀ x y, Radial (Links K) e x → Radial (Links K) e y → G x e=G y e → x=y) := by
  obtain ⟨be,_,_,onto,_,rows,_⟩ := marked_chart r link her span
  have br := axis_bridge r link her span
  have axis (x : X) : Radial (Links K) e x ↔ G x f=𝟘 := by
    refine (xfer_radial r.spine (model_tests F).1.geometry.spine br be (x:=x) rfl).trans
      ((model_axis_iff _).trans ?_)
    exact ⟨fun ⟨_,h⟩ => congrArg Prod.snd h,fun h => ⟨_,pair_eq rfl h⟩⟩
  refine ⟨?_,axis,?_⟩
  · intro a
    obtain ⟨x,val⟩ := onto (a,𝟘)
    exact ⟨x,(axis x).mpr (congrArg Prod.snd val),congrArg Prod.fst val⟩
  intro x y rx ry eq
  exact r.spine.axis ry ((rows _ _).mp
    (pair_eq eq (((axis x).mp rx).trans ((axis y).mp ry).symm)))

/-- Any proposed pairing reads back as exactly the pairing constructed
    from incidence. This also identifies its values off the axes. -/
theorem pairing_readback (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) (x y z : X) :
    Projective.pairing (Links K) e x y z ↔ (G z e,G z f)=(G x y,𝟘) := by
  obtain ⟨be,_,_,_,gram,_⟩ := marked_chart r link her span
  have p := (model_tests F).1.geometry.spine
  refine (xfer_pairing r.spine p (axis_bridge r link her span) be rfl rfl rfl).trans ?_
  let U := (G x e,G x f)
  let V := (G y e,G y f)
  have pair : Projective.pairing Q pe U V (h U V,𝟘) :=
    pair_grid p (model_grid U.1 U.2) (model_grid V.1 V.2) (model_adjoint _) (model_adjoint _)
      (model_times _ _) (model_times _ _) (model_plus _ _)
  have value : h U V=G x y := gram _ _
  rw [value] at pair
  exact ⟨fun h0 => pair_unique p h0 pair,fun eq => eq.symm ▸ pair⟩

theorem scalar_readback (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) (rx : Radial (Links K) e x)
    (ry : Radial (Links K) e y) (z : X) :
    (Plus (Links K) e f x y z ↔ (G z e,G z f)=(G x e+G y e,𝟘)) ∧
    (Times (Links K) e f x y z ↔ (G z e,G z f)=(G x e*G y e,𝟘)) ∧
    (Adjoint (Links K) e f x z ↔ (G z e,G z f)=((G x e)†,𝟘)) := by
  have be := (marked_chart r link her span).1
  have br := axis_bridge r link her span
  have p := (model_tests F).1.geometry.spine
  have ax := (axis_code r link her span).2.1
  have dx : (G x e,G x f)=(G x e,𝟘) := pair_eq rfl ((ax _).mp rx)
  have dy : (G y e,G y f)=(G y e,𝟘) := pair_eq rfl ((ax _).mp ry)
  refine ⟨(r.spine.incidence.projective_plus r.spine.moves _ _ _).symm.trans
    ((xfer_plus r.spine p br be dx dy rfl).trans
      ((p.incidence.projective_plus p.moves _ _ _).trans (model_plus_iff _ _ _))),
    (r.spine.incidence.projective_times r.spine.moves _ _ _).symm.trans
    ((xfer_times r.spine p br be dx dy rfl).trans
      ((p.incidence.projective_times p.moves _ _ _).trans (model_times_iff _ _ _))),?_⟩
  obtain ⟨w,_,val,_⟩ := pair_value r.spine e x
  have adj := pair_hermitian r.spine (r.spine.unit_pair rx) val
  have pair := (pairing_readback r link her span e x w).mp val
  rw [←her x e] at pair
  constructor
  · intro az
    exact adjoint_unique r.spine adj az ▸ pair
  intro eq
  have hz := (pairing_readback r link her span e x z).mpr (by rw [←her x e]; exact eq)
  exact pair_hermitian r.spine (r.spine.unit_pair rx) hz

#print axioms axis_bridge
#print axioms axis_code
#print axioms pairing_readback
#print axioms scalar_readback
end Concise.FieldModel.EventFrame
