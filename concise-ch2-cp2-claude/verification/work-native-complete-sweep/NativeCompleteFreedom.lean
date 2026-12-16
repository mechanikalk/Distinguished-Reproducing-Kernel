import NativeCompleteInput

/-! Before the return test, the orbit of the unit is already the full normal locus. A single action on the whole table realizes any orthogonal normal frame. -/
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


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}

theorem NearTest.bridge (g : NearTest Q K e f o) (d : Transport K D) :
    Bridge Q Q D :=
  ⟨d.1,d.2.1,fun {x y v w} r s =>
    (g.edges x y).trans ((d.bridge.edge r s).trans (g.edges v w).symm)⟩

theorem SurveyInput.orbit (g : SurveyInput Q K e f o) (x : X) :
    LabelOrbit K e x ↔ Normal Q x := by
  have n := g.near
  refine ⟨n.on_orbit,fun u => ?_⟩
  obtain ⟨_,b,d,m,xb,rb,_⟩ := g.2.2.2.2.2.1 x
  have p := n.spine
  obtain ⟨M,l,_,_,mb,keep⟩ := phase p n.anchor n.abelian rb
    (axial_normal p rb (normal_image m xb u))
  have test : ProbeSymmetry Q M := (probe_symmetry_iff p).mpr
    ⟨l.left,l.right,fun r s => keep _ _ _ _ r s⟩
  exact (label_image d xb).mpr ⟨M,⟨l.left,l.right,
    fun r s => n.2.2.1 _ _ _ _ (test.2.2 r s)⟩,mb⟩

theorem SurveyInput.pairs (g : SurveyInput Q K e f o) (x y : X) :
    (∃ D, Transport K D ∧ D e x ∧ D f y) ↔ Normal Q x ∧ Normal Q y ∧ Same Q x o y := by
  have n := g.near
  have p := n.spine
  constructor
  · rintro ⟨_,m,s,t⟩
    have d := n.bridge m
    obtain ⟨u,v,r⟩ := normal_axes p n.anchor
    exact ⟨normal_image d s u,normal_image d t v,d.same s (p.bridge_pin d) t r⟩
  rintro ⟨u,v,r⟩
  obtain ⟨_,m,ex⟩ := (g.orbit x).mpr u
  obtain ⟨_,ty⟩ := m.2.1 y
  have d := n.bridge m
  have ht := normal_image d.flip ty v
  have silent := d.flip.same ex (p.bridge_pin d.flip) ty r
  obtain ⟨_,l,ee,ft⟩ := second_action p n.anchor n.2.2.1 ht silent
  exact ⟨_,label_chain l m,⟨_,ee,ex⟩,⟨_,ft,ty⟩⟩

theorem orbit_walk (g : SurveyInput Q K e f o) (t u : X) :
    FullWalk Q (LabelOrbit K e) A o t u ↔
      ∃ D x y v, Transport K D ∧ D e x ∧ D f y ∧ A o x t v ∧ A x y v u := by
  refine (full_walk_iff g.near.spine
    (fun _ b => normal_live g.near.spine (g.near.on_orbit b))).trans ?_
  constructor
  · rintro ⟨x,y,v,nx,ny,r,l,k⟩
    obtain ⟨_,d,m,n⟩ := (g.pairs x y).mpr ⟨(g.orbit x).mp nx,(g.orbit y).mp ny,r⟩
    exact ⟨_,_,_,_,d,m,n,l,k⟩
  rintro ⟨_,x,y,v,d,m,n,l,k⟩
  obtain ⟨nx,ny,r⟩ := (g.pairs x y).mp ⟨_,d,m,n⟩
  exact ⟨_,_,_,(g.orbit x).mpr nx,(g.orbit y).mpr ny,r,l,k⟩

theorem return_clock (g : SurveyInput Q K e f o) (r : NearRun Q K e f o M h t) :
    OrbitReturn Q K e f o ↔ Exhaustion Q e f o t := by
  refine ⟨r.exhausts g.near,fun run => ?_⟩
  have m := (g.orbit e).mpr (normal_axes g.near.spine g.near.anchor).1
  exact ⟨_,_,_,m,(r.diagonal g.near t).mpr rfl,
    run.restrict (fun z => (g.orbit z).mpr),g.near.unit_row⟩

#print axioms NearTest.bridge
#print axioms SurveyInput.orbit
#print axioms SurveyInput.pairs
#print axioms orbit_walk
#print axioms return_clock
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
