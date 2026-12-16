import MotionFrameProbe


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

theorem mf_orient (h : mf_contacts K e o) (rot : RawOrient K e)
    (g : OrbitEquation K e f o) : Orient K e := by
  have p : PathEquation K e f o (JointStop K e f o) := g
  exact rot.lift p ((mf_contrast h).addresses p)

/-- A motion on the two marks and a single actual slide force
    the exceptional point to have no incidence at all. -/
theorem mf_origin (h : mf_contacts K e o) (rot : RawOrient K e)
    (loc : LocalEdges K e f) (g : OrbitEquation K e f o) :
    Origin (Links K) o := by
  obtain ⟨_,_,_,_,ne⟩ := mf_probe h
  have nf := mf_transverse h loc
  have cov := mf_coverage h
  have ctr := mf_contrast h
  obtain ⟨_,m,me⟩ := (g.productive.mp ctr.populated).slides
  intro y hit
  have tag : ∃ u v, ConstantRow K u v :=
    hit.elim (fun ⟨_,_,_,c⟩ => ⟨_,_,c⟩) (fun ⟨_,_,_,c⟩ => ⟨_,_,c⟩)
  obtain ⟨_,_,c⟩ := tag
  have ho := orbit_static cov (mf_orient h rot g) ctr.2 c
  have rf : Radial (Links K) f o := .inr (by
    rintro ⟨z,p,q⟩
    exact nf (row_partner_contact (row_partner_contact ho q) (links_swap p)))
  have oo : Links K o o := orbit_only_still cov ne (row_partner_contact ho hit) ▸ hit
  exact ne (row_partner_contact ho (links_swap ((m.along me o rf).mp oo)))

theorem mf_active (h : mf_contacts K e o) : ¬ Origin (Links K) e := by
  obtain ⟨_,_,hit,_⟩ := mf_probe h
  exact fun z => z _ hit

theorem mf_full_contact (h : mf_contacts K e o) (ho : Origin (Links K) o) :
    ContactTest K e o := by
  intro x ax
  rcases h x ax with g|⟨M,N,z,t,m,ez,zt,xt,_,only⟩
  · obtain ⟨rfl,_⟩ := g
    exact .inl ⟨rfl,fun p => p.live (mf_active h) ho⟩
  exact .inr ⟨_,pair_then ⟨_,_,m,ez⟩ ⟨_,_,m,zt⟩,xt,only⟩

/-- No excluded middle is needed to find a comparison for a
    nonorigin row. Move the row to a reported point and pull back. -/
theorem mf_rows (h : mf_contacts K e o) (ho : Origin (Links K) o)
    (a : Orient K e) (x : X) : Origin (Links K) x ∨ ∃ y, Links K x y := by
  obtain ⟨v,⟨_,tr,xv⟩,al⟩ := a x
  have br := Transport.links tr
  rcases h v al with p|⟨_,_,_,t,_,_,_,vt,_⟩
  · exact .inl ((br.origin xv).mpr (p.1.symm ▸ ho))
  obtain ⟨y,yt⟩ := br.right t
  exact .inr ⟨_,(br.edge xv yt).mpr vt⟩

#print axioms mf_orient
#print axioms mf_origin
#print axioms mf_active
#print axioms mf_full_contact
#print axioms mf_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
