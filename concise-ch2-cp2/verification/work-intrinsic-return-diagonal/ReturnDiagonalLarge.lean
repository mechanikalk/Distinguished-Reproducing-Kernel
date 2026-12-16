import ReturnLanguageSolution
import ReturnLanguageGap


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Choose t = (1 + 1/d²) + k. The cone order gives 1 ≤ t ≤ t⁶
    and 1/d² ≤ t⁶, hence k < t ≤ t⁶ ≤ (d t⁶)².
    No total order or Archimedean property is required. -/
theorem dg_large (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (fd : Adjoint Q e f d d) (nd : ¬ Origin Q d) (sb : SquareValue Q e f b)
    (bb : Times Q e f b b k) :
    ∃ t u v w z, Adjoint Q e f t t ∧ ¬ Origin Q t ∧ Times Q e f t t u ∧
      Cube Q e u v ∧ Times Q e f d v w ∧ Times Q e f w w z ∧ ¬ NormBelow Q e f z k := by
  have op := Seed.moves p.incidence p.moves
  have cen : NormsCentral Q e f := unit_central ab
  obtain ⟨a,dd⟩ := p.product fd.1 fd.1
  have sa : SquareValue Q e f a := ⟨d,d,fd,dd⟩
  obtain ⟨i,ri,_,ai,_,_⟩ := p.two_sided_inverse (product_axis dd) (p.product_nonzero nd nd dd)
  have si := square_inverse p cen sa ai
  have sk := square_product p cen sb sb bb
  obtain ⟨j,ej⟩ := op.sum_exists p.origin (show Radial Q e e from .inl rfl) ri
  have sj := square_sum p anc (unit_square p) si ej
  have nj := norm_sum_live p (unit_square p) si p.unit ej
  obtain ⟨t,jt⟩ := op.sum_exists p.origin ej.1 (product_axis bb)
  have st := square_sum p anc sj sk jt
  have nt := norm_sum_live p sj sk nj jt
  have et := norm_trans p anc (show NormBelow Q e f e j from ⟨i,si,ej⟩) ⟨k,sk,jt⟩
  have it := norm_trans p anc
    (show NormBelow Q e f i j from ⟨e,unit_square p,op.commute p.origin ej⟩) ⟨k,sk,jt⟩
  obtain ⟨u,tt⟩ := p.product jt.1 jt.1
  obtain ⟨m,uu⟩ := p.product (product_axis tt) (product_axis tt)
  obtain ⟨v,mu⟩ := p.product (product_axis uu) (product_axis tt)
  have su := square_product p cen st st tt
  have sm := square_product p cen su su uu
  have sv := square_product p cen sm su mu
  have tu := norm_mul p cen st (p.unit_right jt.1) tt et
  have eu := norm_trans p anc et tu
  have um := norm_mul p cen su (p.unit_right (product_axis tt)) uu eu
  have mv := norm_mul p cen sm (p.unit_right (product_axis uu)) mu eu
  have tv := norm_trans p anc tu (norm_trans p anc um mv)
  obtain ⟨w,dv⟩ := p.product fd.1 (product_axis mu)
  obtain ⟨z,ww⟩ := p.product (product_axis dv) (product_axis dv)
  obtain ⟨_,dw⟩ := p.product fd.1 (product_axis dv)
  have bound := norm_mul p cen sa ai (p.associate dd dv dw) (norm_trans p anc it tv)
  have vz := norm_mul p cen sv (p.unit_right (product_axis mu))
    (mul_chain p (ab dv) dw ww) bound
  have mul := p.incidence.projective_times p.moves
  refine ⟨t,u,v,w,z,norm_square_fixed p st,nt,tt,⟨m,(mul _ _ _).mpr uu,
    (mul _ _ _).mpr mu⟩,dv,ww,?_⟩
  intro zk
  have kt := op.commute p.origin jt
  exact (norm_strict p kt).mpr nj (norm_antisymm p ⟨j,sj,kt⟩
    (norm_trans p anc tv (norm_trans p anc vz zk)))

#print axioms dg_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
