import NativeRechartFactor

/-! Compare diagonal and crossed return maps by central scaling, then shift to the unit for the complement. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def PointBalance (Q : X → X → Prop) (e o : X) (H : X → X → X → Prop) (x y q t : X) :=
  ∃ u v a b d c, H x x u ∧ H y y v ∧
    H x y a ∧ H y x b ∧
    PointScale Q e o u v d ∧ ¬ Origin Q d ∧ PointScale Q e o a b c ∧
    PointScale Q e o t d c ∧ PointShift Q o t q e

def RowMeasure (Q : X → X → Prop) (e f o : X) := PointBalance Q e o (RowFactor Q e f o)

def RowQuadrance (Q : X → X → Prop) (e f o x y q : X) :=
  ∃ t, RowMeasure Q e f o x y q t

def RowSpread (Q : X → X → Prop) (e f o x y t : X) :=
  ∃ q, RowMeasure Q e f o x y q t

def RowGraph (Q : X → X → Prop) (e f o : X) (A : X → X → X → Prop) :=
  Agree A (RowQuadrance Q e f o) ∨ Agree A (RowSpread Q e f o)

variable (p : Spine Q e f o) (anc : Anchor Q e)
include p anc

theorem factor_axis (h : RowFactor Q e f o x y a) : Radial Q e a := by
  obtain ⟨b,r,_,k⟩ := form_value p true x y
  exact (k _ ((row_factor p anc _ _ _).mp h)).symm ▸ r

omit anc in
theorem point_balance (axis : ∀ {x y z}, K x y z → Radial Q e z)
    (form : Agree K L) (x y q t : X) :
    PointBalance Q e o K x y q t ↔ ReadGram Q e f o L x y q t := by
  constructor
  · rintro ⟨u,v,a,b,d,c,xx,yy,xy,yx,s,n,l,r,k⟩
    have diag : CentreMul Q e f o u v d := ⟨(p.low _).mp (axis yy),s⟩
    have rd := product_axis ((motion_product p _ _ _).mp diag)
    have rt := ((point_scale p _ _ _).mp r).1
    have shift := (offset_at p _ _ _).mpr ((point_shift p _ _ _).mp k)
    obtain ⟨_,m,_,w⟩ := shift.2 rt
    have rq := (p.low _).mpr (link ((p.low e).mp (.inl rfl)) (flip (m.stays w)))
    exact ⟨u,v,a,b,d,c,(form _ _ _).mp xx,(form _ _ _).mp yy,(form _ _ _).mp xy,
      (form _ _ _).mp yx,diag,n,⟨(p.low _).mp (axis yx),l⟩,
      ⟨(p.low _).mp rd,r⟩,rt,rq,.inl rfl,shift.2 rt⟩
  rintro ⟨u,v,a,b,d,c,xx,yy,xy,yx,s,n,l,r,k⟩
  exact ⟨u,v,a,b,d,c,(form _ _ _).mpr xx,(form _ _ _).mpr yy,(form _ _ _).mpr xy,
    (form _ _ _).mpr yx,s.2,n,l.2,r.2,(point_shift p _ _ _).mpr
      ((shift_add p _ _ _).mp k).2.2.2⟩

theorem row_measure (x y q t : X) :
    RowMeasure Q e f o x y q t ↔ ReadGram Q e f o (NearForm Q e f o) x y q t := by
  have form (x y z : X) := (row_factor p anc x y z).trans (near_form p _ _ _).symm
  exact point_balance p (factor_axis p anc) form _ _ _ _

#print axioms PointBalance
#print axioms point_balance
#print axioms RowMeasure
#print axioms RowQuadrance
#print axioms RowSpread
#print axioms RowGraph
#print axioms factor_axis
#print axioms row_measure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
