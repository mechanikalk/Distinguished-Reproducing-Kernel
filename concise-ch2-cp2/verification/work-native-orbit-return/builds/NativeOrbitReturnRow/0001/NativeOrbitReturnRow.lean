import NativeRayBook

/-! A productive path can hold its first entry at the unit. Orientation then gives the entire constant row, and any incidence origin identifies the trial origin. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Grid Same)
open PencilMoves (zero_axis)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o y b h z t : X}

theorem aligned_address (p : Aligned (Links K) e y) : Address K e y := by
  obtain ⟨a,r,row⟩ := p
  apply (address_rows e row).mp
  refine ⟨a,r,?_⟩
  intro M N t u m h k
  obtain ⟨v,l⟩ := m.2.1.2.1 a
  exact (m.swap.link l k).symm.trans (m.swap.link l h)

theorem joint_track_unit (ho : Origin (Links K) o) (lo : Same (Links K) f o e)
    (p : JointTrack K e f o b h z t) : JointTrack K e f o e h e t := by
  intro P init step
  apply p (fun _ y => P e y) init
  rintro x y u v prev ⟨_,_,_,j,_,_,_,g,_⟩ tick
  have d : Grid (Links K) e f e o e := by
    obtain ⟨_,_,_,k,_,ck,_⟩ := g
    exact ⟨.inl rfl,zero_axis ho,ident,k,o,ck,zero_axis ho,ident,flip lo⟩
  exact step e y e v prev ⟨e,j,e,j,d,g,d,g,fun _ _ l => l⟩ tick

theorem Productive.constant_any (s : Productive K e f o) (ho : Origin (Links K) o)
    (a : Orient K e) (r : ∀ x y z, JointRead K e f o x y z → K x y z) : ConstantRow K o e := by
  obtain ⟨_,_,_,_,_,h,t,_,tick,stop,_,path⟩ := s
  obtain ⟨w,M,sw,m,me,mh⟩ := tick
  intro x
  obtain ⟨y,⟨D,d,xy⟩,ay⟩ := a x
  obtain ⟨j,oj⟩ := d.1 o
  have hj := ((Transport.links d).origin oj).mp ho
  apply (d.2.2 oj xy e).mpr
  apply r
  refine ⟨aligned_address ⟨j,zero_axis hj,fun _ => Iff.rfl⟩,aligned_address ay,h,t,e,
    ⟨w,M,sw,m,me,mh⟩,stop,⟨o,M,⟨zero_axis ho,?_⟩,m,me,me⟩,
    joint_track_unit ho (m.along me) path⟩
  exact fun _ _ _ _ _ _ _ => ⟨fun l => (hj _ l).elim,fun l => (ho _ l).elim⟩


theorem Productive.origin_any (s : Productive K e f o) (i : ∃ u, Origin (Links K) u)
    (a : AxisOrbit K e o) (sw : StableSwap K e f) : Origin (Links K) o := by
  obtain ⟨u,hu⟩ := i
  rcases a.1 u ⟨u,zero_axis hu,fun _ => Iff.rfl⟩ with eq|⟨_,_,m,eu⟩
  · exact eq ▸ hu
  have he := (m.zero eu).mpr hu
  obtain ⟨_,t,ef,_⟩ := sw
  have hf := ((Transport.links t).origin ef).mp he
  obtain ⟨_,g,oe⟩ := s.slides
  exact fun y h => he y ((g.along oe y (.inr fun ⟨v,k,_⟩ => hf v k)).mp h)

theorem product_reduction : ReturnsAt K e f o ↔
    (∃ u, Origin (Links K) u) ∧ AxisOrbit K e o ∧ Orient K e ∧ StableSwap K e f ∧
    Productive K e f o ∧ Agree K (SaturatedRead K e f (JointRead K e f o)) := by
  constructor
  · intro m
    exact ⟨⟨o,m.1.2.1⟩,m.1.2.2.1,m.1.2.2.2.1,m.1.2.2.2.2,⟨o,o,e,(m.read o o e).mp (m.1.1 o)⟩,m.2⟩
  rintro ⟨i,a,v,sw,s,r⟩
  have ho := s.origin_any i a sw
  exact ⟨⟨s.constant_any ho v (fun x y z k => (r x y z).mpr
    ⟨x,y,chain_at_self K e f x,chain_at_self K e f y,k⟩),ho,a,v,sw⟩,r⟩

#print axioms aligned_address
#print axioms joint_track_unit
#print axioms Productive.constant_any
#print axioms Productive.origin_any
#print axioms product_reduction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
