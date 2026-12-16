import ReturnForcedRun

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

/-- Shrink d by t⁶ where t is the inverse of 1 + d². The comparison
    d² t + t = 1 gives strictness, and t¹² ≤ t uses only the cone
    of represented norms. The construction works even for d = 0. -/
theorem it_scale_inside (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (fd : Adjoint Q e f d d) :
    ∃ t u v w, Adjoint Q e f t t ∧ ¬ Origin Q t ∧ Times Q e f t t u ∧
      Cube Q e u v ∧ Times Q e f d v w ∧ Adjoint Q e f w w ∧ UnitInterior Q w := by
  have op := Seed.moves p.incidence p.moves
  have cen : NormsCentral Q e f := unit_central ab
  obtain ⟨a,dd⟩ := p.product fd.1 fd.1
  have sa : SquareValue Q e f a := ⟨d,d,fd,dd⟩
  obtain ⟨b,ea⟩ := op.sum_exists p.origin (show Radial Q e e from .inl rfl) (product_axis dd)
  have sb := square_sum p anc (unit_square p) sa ea
  have nb := norm_sum_live p (unit_square p) sa p.unit ea
  obtain ⟨t,rt,nt,bt,_,_⟩ := p.two_sided_inverse ea.1 nb
  have st := square_inverse p cen sb bt
  obtain ⟨c,at'⟩ := p.product (product_axis dd) rt
  have tc := p.right_dist ea (p.unit_left rt) at' bt
  have ct := op.commute p.origin tc
  have te : NormBelow Q e f t e := ⟨c,square_product p cen sa st at',tc⟩
  obtain ⟨u,tt⟩ := p.product rt rt
  obtain ⟨m,uu⟩ := p.product (product_axis tt) (product_axis tt)
  obtain ⟨v,mu⟩ := p.product (product_axis uu) (product_axis tt)
  obtain ⟨k,vv⟩ := p.product (product_axis mu) (product_axis mu)
  have su := square_product p cen st st tt
  have sm := square_product p cen su su uu
  have sv := square_product p cen sm su mu
  have ut := norm_mul p cen st tt (p.unit_right rt) te
  have ue := norm_trans p anc ut te
  have le := norm_mul p cen su uu (p.unit_right (product_axis tt)) ue
  have vm := norm_mul p cen sm mu (p.unit_right (product_axis uu)) ue
  have vt := norm_trans p anc vm (norm_trans p anc le ut)
  have kv := norm_mul p cen sv vv (p.unit_right (product_axis mu)) (norm_trans p anc vt te)
  obtain ⟨w,dv⟩ := p.product fd.1 (product_axis mu)
  have fw := fd.product p (norm_square_fixed p sv) dv (ab dv)
  obtain ⟨z,ak⟩ := p.product (product_axis dd) (product_axis vv)
  have ww := product_rectangle p ab dv dv dd vv ak
  have zc := norm_mul p cen sa ak at' (norm_trans p anc kv vt)
  have ce : NormBelow Q e f c e := ⟨t,st,ct⟩
  have ne : z≠e := fun eq => (norm_strict p ct).mpr nt
    (norm_antisymm p ce (eq ▸ zc))
  obtain ⟨i,si,zi⟩ := norm_trans p anc zc ce
  have mul := p.incidence.projective_times p.moves
  refine ⟨t,u,v,w,norm_square_fixed p st,nt,tt,
    ⟨m,(mul _ _ _).mpr uu,(mul _ _ _).mpr mu⟩,dv,fw,?_⟩
  exact (unit_interior_iff p anc w).mpr
    ⟨i,⟨z,line_pair p fw.1 fw ww,(p.incidence.projective_plus p.moves _ _ _).mpr zi⟩,
      si,(norm_strict p zi).mp ne⟩

/-- Roots of the fixed outputs strictly inside the unit ball suffice
    for the entire growth law. For each live fixed x, shrink x³ by a
    sixth power and undo the scale on the resulting square root. -/
theorem it_shrink (r : ReturnsAt K e f o)
    (test : ∀ d, Adjoint (Links K) e f d d → (∃ x, K x e d) → UnitInterior (Links K) d →
      ∃ s, Times (Links K) e f s s d) : cl_full K := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  apply (sy_roots r).mp
  intro x fx
  rcases p.split fx.1 with z|nx
  · obtain rfl := p.pin z
    exact ⟨_,p.times_zero_left fx.1⟩
  obtain ⟨c,xx⟩ := p.product fx.1 fx.1
  obtain ⟨d,cx⟩ := p.product (product_axis xx) fx.1
  have mul := p.incidence.projective_times p.moves
  have xd : Cube (Links K) e x d := ⟨c,(mul _ _ _).mpr xx,(mul _ _ _).mpr cx⟩
  have fd := (fx.product p fx xx xx).product p fx cx (ab cx)
  obtain ⟨t,u,v,w,_,nt,tt,uv,dv,fw,iw⟩ := it_scale_inside p anc ab fd
  obtain ⟨a,xu⟩ := p.product fx.1 (product_axis tt)
  have aw := Range.cube_pair p ab xd uv xu dv
  obtain ⟨_,yy⟩ := test w fw (pp_emit r (product_axis xu) aw) iw
  exact dg_unscale p ab nx nt tt xu aw yy

#print axioms it_scale_inside
#print axioms it_shrink
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
