import AlignUnique

/- Compare raw ternary relations. A correspondence covers both carriers
   and respects every triple. No frame, candidate space, or enumeration
   of spaces occurs in the classification statement. -/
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
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)

variable {T : Y → Y → Y → Prop}

theorem preserve_pole {G : X → Y → Prop}
    (left : ∀ x, ∃ p, G x p) (right : ∀ p, ∃ x, G x p)
    (keep : ∀ x y z p q t, G x p → G y q → G z t → (K x y z ↔ T p q t)) :
    Pole K → Pole T := by
  have row {x z p t} (xp : G x p) (zt : G z t) (r : Profile.ConstantRow K x z) :
      Profile.ConstantRow T p t := by
    intro q
    obtain ⟨y,yq⟩ := right q
    exact (keep _ _ _ _ _ _ xp yq zt).mp (r y)
  rintro ⟨o,e,u,z,w,hit,v⟩
  obtain ⟨p,op⟩ := left o
  obtain ⟨q,eq⟩ := left e
  obtain ⟨t,zt⟩ := left z
  obtain ⟨s,ws⟩ := left w
  exact ⟨p,q,row op eq u,t,s,(keep _ _ _ _ _ _ eq eq zt).mp hit,row zt ws v⟩

theorem sign_equal {s t : Bool} (g : s=false ↔ t=false) : s=t := by
  cases s
  · exact (g.mp rfl).symm
  cases t
  · exact g.mpr rfl
  exact rfl

theorem closed_tables_iff (a : Flow.ClosedTable K) (b : Flow.ClosedTable T) :
    (∃ G : X → Y → Prop, (∀ x, ∃ p, G x p) ∧ (∀ p, ∃ x, G x p) ∧
      ∀ x y z p q t, G x p → G y q → G z t → (K x y z ↔ T p q t)) ↔
    (Pole K ↔ Pole T) := by
  constructor
  · rintro ⟨G,left,right,keep⟩
    exact ⟨preserve_pole left right keep,preserve_pole (G:=Profile.Reverse G) right left
      (fun p q t x y z xp yq zt => (keep x y z p q t xp yq zt).symm)⟩
  intro sign
  obtain ⟨e,f,i,s,r,tag,tab⟩ := a.output
  obtain ⟨l,m,j,t,u,tag',tab'⟩ := b.output
  have eq := sign_equal (tag.symm.trans (sign.trans tag'))
  subst t
  have g := full_comparison (Basis.full_iff.mpr r) (Basis.full_iff.mpr u)
  refine ⟨_,g.1.left,g.1.right,?_⟩
  intro x y z p q v xp yq zv
  exact (tab x y z).trans ((transfer_signed_all r.1.inputs u.1.inputs g xp yq zv s).trans
    (tab' p q v).symm)

#print axioms preserve_pole
#print axioms sign_equal
#print axioms closed_tables_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
