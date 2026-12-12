import NativeJointConstructedGeometry

/-! Distinguish the two normalized geometric readouts. Directional spread is
the retained orthogonal norm, as in ConstructedGeometry.spread. Point-line
spread is the discarded norm, matching the existing QuadranceSpread convention.
Both quantities below are constructed from the projection, not imported values.
No general division, projectivization, positivity or anisotropy is asserted.
-/
namespace Concise.NativeJointConstructedReadouts
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
open NativeJointOperatorScalarsQuotient NativeJointOperatorReflectionQuotient
open NativeJointConstructedGeometry
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G) (K : Reflection G J)

def discarded (x p : Coord G J) : Coord G J := scale G J (pairing G J K p x) p
def pointLineSpread (x p : Coord G J) : Scalar G J := norm G J K (discarded G J K x p)

theorem discarded_norm (x p : Coord G J) (hp : norm G J K p = one G J) :
    pointLineSpread G J K x p =
      mul G J (pairing G J K p x) (star G J K (pairing G J K p x)) := by
  change pairing G J K p p = one G J at hp
  unfold pointLineSpread norm discarded
  rw [pairing_scale_left, pairing_scale_right, hp, mul_one, mul_comm]

theorem quadrance_add_pointLineSpread (x p : Coord G J)
    (hp : norm G J K p = one G J) :
    add G J (quadrance G J K x p) (pointLineSpread G J K x p) = norm G J K x := by
  unfold quadrance
  rw [projection_norm G J K x p hp, discarded_norm G J K x p hp,
    add_assoc, neg_add, add_zero]

theorem normalized_complement (x p : Coord G J)
    (hx : norm G J K x = one G J) (hp : norm G J K p = one G J) :
    add G J (spread G J K x p) (pointLineSpread G J K x p) = one G J :=
  (quadrance_add_pointLineSpread G J K x p hp).trans hx

theorem retained_discarded_orthogonal (x p : Coord G J)
    (hp : norm G J K p = one G J) :
    pairing G J K (projected G J K x p) (discarded G J K x p) = zero G J := by
  unfold discarded
  rw [pairing_scale_right, pairing_swap G J K p (projected G J K x p),
    projection_orthogonal G J K x p hp, star_zero, mul_zero]

theorem projection_decomposition (x p : Coord G J) :
    plus G J (projected G J K x p) (discarded G J K x p) = x := by
  change (coordinateGroup G J).add
    ((coordinateGroup G J).add x ((coordinateGroup G J).neg (discarded G J K x p)))
    (discarded G J K x p) = x
  rw [(coordinateGroup G J).add_assoc, (coordinateGroup G J).neg_add,
    (coordinateGroup G J).add_zero]

end Concise.NativeJointConstructedReadouts
