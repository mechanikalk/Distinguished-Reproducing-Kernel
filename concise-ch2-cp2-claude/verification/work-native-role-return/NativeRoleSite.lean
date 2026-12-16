import NativeRoleSiteLive

/-! Recover both sections, then all orbit witnesses from a single measured pencil. Occupancy supplies activity constructively. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M D : X → X → Prop} {B : X → Prop}

theorem WeakSite.axis_image (g : WeakSite Q e f o) (rx : Radial Q e x) :
    ImagePoint Q e o x := by
  obtain ⟨_,_,fix,v⟩ := g.read x
  obtain rfl := fix rx
  exact v.imp id (fun ⟨_,j,k,l,_⟩ => ⟨_,j,k,l⟩)

theorem WeakSite.sections (g : WeakSite Q e f o) (m : Slide Q f M) (me : M o e)
    (ne : ¬ Origin Q e) : TwoSections Q e f o := by
  refine ⟨?_,fun _ z => ⟨g.zero z,g.pin m me ne z⟩,?_⟩
  · intro x
    obtain ⟨a,s,_,h|⟨D,d,k,t,p⟩⟩ := g.read x
    · exact .inl (h ▸ s)
    obtain ⟨y,u⟩ := d.onto x
    exact .inr ⟨D,y,d,k,u,(d.compare ne t u).mpr s,fun _ _ b c => (p _ b).trans (p _ c).symm⟩
  intro x y rx ry h
  exact g.origin y ((g.low m me ne (g.axis_image rx) y ry).mpr h)

theorem WeakSite.spine (g : WeakSite Q e f o) (m : Slide Q f M) (me : M o e)
    (ne : ¬ Origin Q e) : Spine Q e f o := by
  obtain ⟨_,d,ef,_⟩ := g.exchange
  have nf : ¬ Origin Q f := fun hf => ne ((d.origin ef).mpr hf)
  have r := section_resolve g.origin ne nf (g.sections m me ne) g.exchange
  have rot := slice_normalize g.origin d ef ne r g.thin g.sweep
  obtain ⟨a,k⟩ := m.onto o
  exact offset_spine ⟨g.origin,fun h => g.reverse (g.low m me ne h),g.exchange,rot,r⟩
    ne ⟨M,a,slide_relation m,me,k⟩

theorem WeakSite.site (g : WeakSite Q e f o) (m : Slide Q f M) (me : M o e)
    (ne : ¬ Origin Q e) : IncidenceSite Q e f o := by
  have p := g.spine m me ne
  exact ⟨g.origin,fun _ _ => p.reverse,g.sections m me ne,g.exchange,p.orbits⟩

theorem WeakSite.retained (g : WeakSite (KernelEdges K) e f o)
    (v : Populated (Evolve (KernelEdges K) e f o B))
    (keep : ∀ x y z, Evolve (KernelEdges K) e f o B x y z → K x y z) :
    Retained K e f o B := by
  obtain ⟨x,y,z,k⟩ := id v
  have active := g.active (K:=K) ⟨x,y,z,keep _ _ _ k⟩ (fun _ _ h => h)
  obtain ⟨_,_,_,⟨_,_,_,_,m,me,_⟩,_⟩ := k
  exact ⟨g.site m me active,v,keep⟩

#print axioms WeakSite.axis_image
#print axioms WeakSite.sections
#print axioms WeakSite.spine
#print axioms WeakSite.site
#print axioms WeakSite.retained
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
