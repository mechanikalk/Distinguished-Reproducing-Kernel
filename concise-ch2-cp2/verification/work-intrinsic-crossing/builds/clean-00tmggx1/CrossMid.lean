import CrossBase

/- For A + B = Z + Z, pairing against a common neighbour gives twice
   the same scalar. Cancellation of the nonzero mark two recovers
   the pairing at the midpoint. -/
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
open NativeIncidencePlane (AddPoint)

theorem crossing_chord_iff (h : Three Q e f i) (ab : AddPoint Q e f a b w)
    (zz : AddPoint Q e f z z w) (ac : Q a c) : Q b c ↔ Q z c := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,pa⟩ := p.pairing_exists r s a c
  obtain ⟨_,pb⟩ := p.pairing_exists r s b c
  obtain ⟨_,pz⟩ := p.pairing_exists r s z c
  obtain ⟨_,pw⟩ := p.pairing_exists r s w c
  have left := p.gram_add r s h.no_box ab pa pb pw
  have right := p.gram_add r s h.no_box zz pz pz pw
  have neg := (h.edge_pairing pa).mp ac
  have basic := Basis.basic_of_three h
  apply (h.edge_pairing pb).trans
  apply Iff.trans _ (h.edge_pairing pz).symm
  constructor
  · intro nb
    obtain rfl := basic.opposite_single nb neg
    obtain ⟨_,two⟩ := p.sum_exists ho (a:=e) (b:=e) (.inl rfl) (.inl rfl)
    exact PencilMoves.cancel_factor (p.full_rays r s) (h.two_nonzero two)
      (Profile.Cubic.double h two left) (Profile.Cubic.double h two right) ▸ neg
  intro nz
  obtain rfl := basic.opposite_single nz neg
  exact p.cancel ho right left ▸ neg

theorem crossing_mid_iff (h : Three Q e f i) (opp : Opposite Q e f e j)
    (dx : Plus Q e f x x u) (dy : Plus Q e f y y v) (sum : Plus Q e f x y z)
    (ga : Grid Q e f u e a) (gb : Grid Q e f v j b) (ac : Q a c) : Q b c ↔ Q z c := by
  obtain ⟨o,ho,ej⟩ := opp
  have p := h.ground.2.moves
  obtain ⟨w,uv⟩ := p.sum_exists ho dx.1 dy.1
  have zz := Profile.Cubic.crossed h dx dy sum sum uv
  have gw := p.on_axis uv.1 ho
  have gz := p.on_axis sum.1 ho
  exact crossing_chord_iff h ⟨_,_,_,_,_,_,ga,gb,uv,ej,gw⟩
    ⟨_,_,_,_,_,_,gz,gz,zz,p.plus_zero (zero_axis ho) ho,gw⟩ ac

theorem crossing_mid (h : Three Q e f i) (opp : Opposite Q e f e j)
    (dx : Plus Q e f x x u) (dy : Plus Q e f y y v) (sum : Plus Q e f x y z)
    (ga : Grid Q e f u e a) (gb : Grid Q e f v j b) (ac : Q a c) (bc : Q b c) : Q z c :=
  (crossing_mid_iff h opp dx dy sum ga gb ac).mp bc

#print axioms crossing_chord_iff
#print axioms crossing_mid_iff
#print axioms crossing_mid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
