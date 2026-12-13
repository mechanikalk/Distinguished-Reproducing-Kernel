import NativePencilOrbitGroup

/-! Compare a sum of two grid points at a common corner. Summing rows or columns gives the same scalar. The case of a zero entry gives additive associativity. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Radial Grid Same Corner)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z w o a b : X}
variable {K : X → X → X → Prop}

open NativeIncidencePlane (Plus AddPoint)
variable {c d u v t : X}

theorem Spine.plus_medial (p : Spine Q e f o) (ab : Plus Q e f a b u) (cd : Plus Q e f c d v)
    (ac : Plus Q e f a c w) (bd : Plus Q e f b d t) (wt : Plus Q e f w t y) :
    Plus Q e f u v y := by
  obtain ⟨ru,l,k,gl,ck,lu⟩ := ab
  obtain ⟨rv,r,j,gr,cj,rv'⟩ := cd
  obtain ⟨ry,s,h,gs,ch,sy⟩ := wt
  have add : AddPoint Q e f l r s := ⟨_,_,_,_,_,_,gl,gr,ac,bd,gs⟩
  have m := p.incidence
  exact m.compare p.moves (m.point_sum p.moves).toProbeSum p.origin ck ru rv ry
    (flip lu) (flip (m.change_corner cj ck rv')) (flip (m.change_corner ch ck sy)) add

theorem Spine.plus_assoc (p : Spine Q e f o) (ab : Plus Q e f a b u) (bc : Plus Q e f b c v)
    (uc : Plus Q e f u c x) (av : Plus Q e f a v y) : x=y := by
  have m := Seed.moves p.incidence p.moves
  have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr ab).1
  have rc := ((p.incidence.projective_plus p.moves _ _ _).mpr bc).2.1
  have oc := m.commute p.origin (m.plus_zero rc p.origin)
  exact p.incidence.single p.moves uc (p.plus_medial ab oc (m.plus_zero ra p.origin) bc av)

#print axioms Spine.plus_medial
#print axioms Spine.plus_assoc
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
