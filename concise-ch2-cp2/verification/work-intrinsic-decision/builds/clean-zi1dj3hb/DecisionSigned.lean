import DecisionCompare

/- Transport both signs under the same correspondence, including the
   totalized reciprocal at zero. Compare outputs on the recovered axis. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' : Y}
open PencilMoves (signed_axis gram_axis)

theorem transfer_cube (h : Three Q e f i) (k : Three R l m j')
    (d : Profile.Covers Q e f i R l m j')
    (ax : Link Q e f i R l m j' x p) (az : Link Q e f i R l m j' z t')
    (cube : Seed.Cube Q e x z) : Seed.Cube R l p t' := by
  have u := panel_of_three h
  have v := panel_of_three k
  have op := d.scalar h k
  obtain ⟨y,aa,ba⟩ := cube
  have first := (u.times_iff _ _ _).mp aa
  obtain ⟨_,ay⟩ := d.total h y (product_axis first)
  exact ⟨_,(v.times_iff _ _ _).mpr (op.times h k ax ax ay first),
    (v.times_iff _ _ _).mpr (op.times h k ay ax az ((u.times_iff _ _ _).mp ba))⟩

theorem transfer_signed (h : Three Q e f i) (k : Three R l m j')
    (d : Profile.Covers Q e f i R l m j')
    (mx : Profile.Matches Q e f i x R l m j' p) (my : Profile.Matches Q e f i y R l m j' q)
    (az : Link Q e f i R l m j' z t') (sign : Bool)
    (value : Dual Q e sign x y z) : Dual R l sign p q t' := by
  have u := panel_of_three h
  have v := panel_of_three k
  have op := d.scalar h k
  obtain ⟨w,form,g⟩ := value
  have read := (u.form_iff _ _ _ _).mp form
  obtain ⟨w',aw⟩ := d.total h w (signed_axis read)
  obtain ⟨b,pair,sum⟩ := read
  obtain ⟨b',ab⟩ := d.total h b (gram_axis pair)
  have mapped := d.map_pair h k mx my pair ab
  refine ⟨w',(v.form_iff _ _ _ _).mpr ⟨b',mapped,?_⟩,?_⟩
  · cases sign with
    | true => exact op.plus h k op.unit ab aw sum
    | false => exact op.plus h k ab aw op.unit sum
  cases sign with
  | true => exact transfer_cube h k d aw az g
  | false =>
    obtain ⟨a,cube,inv⟩ := g
    obtain ⟨_,_,ba⟩ := id cube
    obtain ⟨_,aa⟩ := d.total h a (product_axis ((u.times_iff _ _ _).mp ba))
    refine ⟨_,transfer_cube h k d aw aa cube,?_⟩
    rcases inv with ⟨oa,oz⟩|inv
    · exact .inl ⟨(op.origin aa).mp oa,(op.origin az).mp oz⟩
    exact .inr ((v.inverse_iff _ _).mpr
      (op.times h k aa az op.unit ((u.inverse_iff _ _).mp inv)))

theorem endpoint_signed (h : Three Q e f i) (k : Three R l m j')
    (get : Receives Q e f i R l m j') (give : Receives R l m j' Q e f i)
    (agree : EndpointIncidence Q e f i R l m j')
    (mx : EndpointGrid Q e f i R l m j' x p) (my : EndpointGrid Q e f i R l m j' y q)
    (az : EndpointAxis Q e f i R l m j' z t') (sign : Bool) :
    Dual Q e sign x y z ↔ Dual R l sign p q t' := by
  have tab := (same_table_iff_endpoint_incidence h k).mpr ⟨get,give,agree⟩
  have ax := mx.matches h k tab
  have ay := my.matches h k tab
  have out := az.link h k tab
  exact ⟨transfer_signed h k tab.1 ax ay out sign,
    transfer_signed k h tab.2 ax.symm ay.symm out.flip sign⟩

#print axioms transfer_cube
#print axioms transfer_signed
#print axioms endpoint_signed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
