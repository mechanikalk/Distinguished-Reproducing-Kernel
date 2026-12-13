import NativePencilOrbitPlane

/-! Pull a sum through a parallel correspondence fixing the origin.
A putative edge of a self-opposite scalar allows that scalar to serve
as the image of the unit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
open Seed
open NativeIncidencePlane (Origin Radial Opposite)
variable {X : Type} {Q M : X → X → Prop} {e f o x y z a b c : X}
variable (p : Spine Q e f o)
include p

theorem parallel_pull (m : Generation.Parallel Q M) (fix : M o o)
    (xa : M x a) (yb : M y b) (zc : M z c) (s : IntrinsicSum Q a b c) :
    IntrinsicSum Q x y z := by
  obtain ⟨T,h,t⟩ := s
  let R := fun u v w => ∃ j k l, M u j ∧ M v k ∧ M w l ∧ T j k l
  refine ⟨R,⟨?_,?_,?_⟩,a,b,c,xa,yb,zc,t⟩
  · intro u v
    obtain ⟨j,mj⟩ := m.total u
    obtain ⟨k,mk⟩ := m.total v
    obtain ⟨l,out⟩ := h.total j k
    obtain ⟨_,ml⟩ := m.onto l
    exact ⟨_,j,k,l,mj,mk,ml,out⟩
  · intro u hu v
    obtain rfl := p.pin hu
    obtain ⟨j,mj⟩ := m.total v
    exact ⟨⟨_,j,j,fix,mj,mj,(h.zero hu j).1⟩,⟨j,_,j,mj,fix,mj,(h.zero hu j).2⟩⟩
  · rintro k _ _ _ _ _ _ nk dx dy ⟨_,_,_,u,v,w,g⟩ ⟨_,_,_,u',v',w',g'⟩
    exact (m.compare nk w w').mpr
      (h.compatible nk ((m.compare nk u u').mp dx) ((m.compare nk v v').mp dy) g g')

theorem no_double_zero (hne : ¬ Opposite Q e f e e) (h : Opposite Q e f z z) : Origin Q z := by
  intro t hit
  obtain ⟨a,ha,sum⟩ := h
  obtain rfl := p.pin ha
  obtain ⟨rz,_,ro,g⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr sum
  obtain ⟨_,_,m,ho,fix,mz⟩ := p.scale z rz (fun hz => hz t hit)
  obtain rfl := p.pin ho
  exact hne ⟨_,ha,(p.incidence.projective_plus p.moves _ _ _).mp
    ⟨.inl rfl,.inl rfl,ro,p.parallel_pull m fix mz mz fix g⟩⟩

#print axioms parallel_pull
#print axioms no_double_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
