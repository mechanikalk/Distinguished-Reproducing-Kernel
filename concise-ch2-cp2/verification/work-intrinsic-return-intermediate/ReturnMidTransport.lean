import ReturnMidForms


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

variable {L : X → X → X → Prop}

variable {R S T U V : X → X → Prop}


/-- Scaling both points multiplies their pairing by the norm. -/
theorem mi_scale (p : Spine Q e f o) (ab : Abelian Q e f)
    (sc : ProjectiveScale Q e c x u) (tc : ProjectiveScale Q e c y v)
    (sa : ProjectiveScale Q e a x z) (sb : ProjectiveScale Q e b u w)
    (cj : Adjoint Q e f c j) (cj' : Times Q e f c j k) (bk : Times Q e f b k a) :
    SameProbes Q z y w v := by
  obtain ⟨d,_,xy,_⟩ := pair_value p x y
  obtain ⟨t,xt⟩ := scale_full p cj.1 x
  obtain ⟨l,jd⟩ := p.product cj.1 xy.1
  have xv := (scalar_adjoint p ab (cj.reverse p) xt tc l).mp (scale_pairing_left p xt xy jd)
  obtain ⟨g,cl⟩ := p.product sc.1 xv.1
  have uv := scale_pairing_left p sc xv cl
  obtain ⟨h,bg⟩ := p.product sb.1 uv.1
  have ad := p.associate bk (p.associate cj' jd cl) bg
  exact (probe_equal p (scale_pairing_left p sa xy ad) (scale_pairing_left p sb uv bg)).mpr rfl

/-- The same correspondence preserves the values on every cell
    in both tables, with no output relabeling. -/
theorem mi_transport (du : Partners K L e f o)
    (m : LinkedPair K M N) (s : LinkedPair K R S)
    (ea : M e a) (eb : R e b)
    (norm : SquareValue (Links K) e f k) (bk : Times (Links K) e f b k a) :
    ∃ U V, LinkedPair K U V ∧ Bridge (ProbeHit (Links K) M) (ProbeHit (Links K) R) U ∧
      ∀ {x y z u v w}, U x u → U y v → M x z → R u w → ∀ d,
        (K z y d ↔ K w v d) ∧ (L z y d ↔ L w v d) := by
  have r := datum_returns_at du.1
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨c,j,cj,n⟩ := norm
  obtain ⟨_,na,fm⟩ := script_sign_linked_read r m ea
  have mul := p.incidence.projective_times p.moves
  have nk := (live_factors p ((mul _ _ _).mpr bk) na).2
  have nc := (live_factors p ((mul _ _ _).mpr n) nk).1
  obtain ⟨V,g⟩ := script_sign_linked_scale r cj.radial nc
  have fs := (script_sign_linked_read r s eb).2.2
  have test {x y z u v w} (xu : ProjectiveScale (Links K) e c x u)
      (yv : ProjectiveScale (Links K) e c y v) (xz : M x z) (uw : R u w) :=
    mi_scale p ab xu yv (fm _ _ xz) (fs _ _ uw) cj n bk
  refine ⟨_,_,g,⟨g.1.1,g.1.2.1,?_⟩,fun h l i o => ro_sign_labels du (test h l i o)⟩
  intro x y u v xu yv
  obtain ⟨z,yz⟩ := m.1.1 y
  obtain ⟨w,vw⟩ := s.1.1 v
  have sym : ∀ x y, Links K x y → Links K y x := fun _ _ => links_swap
  have me := sc_pair_of (Q:=Links K) (fun _ _ => Iff.rfl) m
  have se := sc_pair_of (Q:=Links K) (fun _ _ => Iff.rfl) s
  exact (mi_read sym me yz).trans ((pr_edge (ro_sign_flip p (test yv xu yz vw))).trans
    (mi_read sym se vw).symm)

#print axioms mi_scale
#print axioms mi_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
