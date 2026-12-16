import SignedPathClosure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)
open PencilMoves (zero_axis)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- A parallelogram on contact lines identifies the opposite of a
    label. Soundness allows arbitrary directions in the diagram. To
    draw one, use the second axis, the unit axis and their corner. -/
theorem hs_point_mirror (p : Spine Q e f o) (rx : Radial Q e x) :
    (∃ i j d z, ¬ Origin Q i ∧ ¬ Origin Q j ∧ ¬ Origin Q d ∧
      (∀ w, Same Q i o w → Same Q d o w → Origin Q w) ∧
      Same Q i o x ∧ Same Q i o y ∧ Same Q j o z ∧ Same Q d x z ∧
      ∀ t, Same Q i z t → Same Q j y t → Same Q d o t) ↔
    IntrinsicSum Q x y o := by
  have s := p.incidence.point_sum p.moves
  constructor
  · rintro ⟨i,j,d,z,ni,nj,nd,cut,ox,oy,oz,xz,finish⟩
    obtain ⟨w,xy⟩ := s.total x y
    obtain ⟨t,zy⟩ := s.total z y
    have iw := s.compatible ni ox oy (s.zero p.origin o).1 xy
    have it := s.compatible ni (fun _ _ => Iff.rfl) oy (s.zero p.origin z).2 zy
    have jt := s.compatible nj oz (fun _ _ => Iff.rfl) (s.zero p.origin y).1 zy
    have dt := finish t it jt
    have wt := s.compatible nd xz (fun _ _ => Iff.rfl) xy zy
    have wo := p.pin (cut w iw (fun a ra => (dt a ra).trans (wt a ra).symm))
    exact (p.incidence.intrinsic_sum p.moves _ _ _).mp (wo ▸ xy)
  intro h
  have xy := (p.incidence.intrinsic_sum p.moves _ _ _).mpr h
  have oo : IntrinsicSum Q o o o :=
    (p.incidence.intrinsic_sum p.moves _ _ _).mp (s.zero p.origin o).1
  have ox := (p.low x).mp rx
  have oy := ((negate_parallel p).compare p.upright oo h).mp ox
  obtain ⟨d,ck⟩ := p.corner
  have live : ¬ Origin Q d := by
    intro bad
    have eq := p.pin bad
    have de : Same Q e o e := eq ▸ (show Same Q e d e from fun w rad => (ck.1 w rad).symm)
    exact p.unit ((p.silent (.inl rfl) de).symm ▸ p.origin)
  obtain ⟨z,gz⟩ := p.incidence.make p.moves (zero_axis p.origin) rx
  have xz := p.incidence.corner_axis p.moves p.origin ck gz
  refine ⟨f,e,d,z,p.upright,p.unit,live,?_,ox,oy,gz.2.2.1,xz,?_⟩
  · intro w fw dw
    have ow := p.incidence.corner_unique p.moves ck (zero_axis p.origin) ((p.low w).mpr fw) dw
    exact ow ▸ p.origin
  intro t zt yt
  obtain ⟨w,zy⟩ := s.total z y
  have zw := s.compatible p.upright (fun _ _ => Iff.rfl) oy (s.zero p.origin z).2 zy
  have yw := s.compatible p.unit gz.2.2.1 (fun _ _ => Iff.rfl) (s.zero p.origin y).1 zy
  have wt : SameRow Q w t := p.separate (fun a ra => (yw a ra).symm.trans (yt a ra))
    (fun a ra => (zw a ra).symm.trans (zt a ra))
  have ow := s.compatible live xz (fun _ _ => Iff.rfl) xy zy
  exact fun a ra => (ow a ra).trans (wt a)

#print axioms hs_point_mirror
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
