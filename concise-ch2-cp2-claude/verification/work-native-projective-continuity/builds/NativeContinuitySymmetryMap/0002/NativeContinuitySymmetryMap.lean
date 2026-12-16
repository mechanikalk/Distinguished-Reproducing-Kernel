import NativeContinuityBounds

/-! Transport the scalar graphs by relabeling, fixing only the unit.
The inverse transport of a dilation is a relation on preimages. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball SquareNorm)
open Projective (Mark plus times star opposite)
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z a b d t : X}

section
variable (g : Relabel Q Q) (ge : g.send e=e)
include g ge

theorem map_radial (x : X) : Radial Q e x ↔ Radial Q e (g.send x) := by
  have t := g.radial e x
  rw [ge] at t
  exact t

theorem map_plus (x y z : X) :
    plus Q e x y z ↔ plus Q e (g.send x) (g.send y) (g.send z) := by
  have d : Bridge Q Q (fun l u => g.send l=u) :=
    ⟨fun l => ⟨_,rfl⟩,g.onto,fun eq₁ eq₂ => eq₁ ▸ eq₂ ▸ g.respects _ _⟩
  exact and_congr (map_radial g ge x) (and_congr (map_radial g ge y)
    (and_congr (map_radial g ge z) (d.intrinsic rfl rfl rfl)))

theorem map_times (x y z : X) :
    times Q e x y z ↔ times Q e (g.send x) (g.send y) (g.send z) := by
  refine and_congr (map_radial g ge x) (and_congr (map_radial g ge y)
    (and_congr (map_radial g ge z) ?_))
  constructor
  · rintro ⟨D,d,dx,dz⟩
    let M := fun u v => ∃ a b, g.send a=u ∧ g.send b=v ∧ D a b
    refine ⟨M,⟨?_,?_,?_⟩,⟨e,x,ge,rfl,dx⟩,y,z,rfl,rfl,dz⟩
    · intro u
      obtain ⟨a,rfl⟩ := g.onto u
      obtain ⟨b,db⟩ := d.total a
      exact ⟨_,a,b,rfl,rfl,db⟩
    · rintro _ _ ⟨_,_,rfl,rfl,t⟩
      exact (g.radial _ _).mp (d.ray t)
    · rintro k _ _ _ _ nk s ⟨_,_,rfl,rfl,u⟩ ⟨_,_,rfl,rfl,v⟩
      obtain ⟨l,rfl⟩ := g.onto k
      exact (g.same _ _ _).mp (d.compatible (fun o => nk ((g.origin _).mp o))
        ((g.same _ _ _).mpr s) u v)
  · rintro ⟨D,d,dx,dz⟩
    let M := fun u v => D (g.send u) (g.send v)
    refine ⟨M,⟨?_,fun h => (g.radial _ _).mpr (d.ray h),?_⟩,?_,dz⟩
    · intro a
      obtain ⟨u,t⟩ := d.total (g.send a)
      obtain ⟨v,rfl⟩ := g.onto u
      exact ⟨v,t⟩
    · intro k _ _ _ _ nk s u v
      exact (g.same _ _ _).mpr (d.compatible (fun o => nk ((g.origin _).mpr o))
        ((g.same _ _ _).mp s) u v)
    · show D (g.send e) (g.send x)
      rw [ge]
      exact dx

theorem map_opposite (x y : X) :
    opposite Q e x y ↔ opposite Q e (g.send x) (g.send y) := by
  constructor
  · rintro ⟨o,h,s⟩
    exact ⟨_,(g.origin _).mp h,(map_plus g ge _ _ _).mp s⟩
  · rintro ⟨u,h,s⟩
    obtain ⟨o,rfl⟩ := g.onto u
    exact ⟨_,(g.origin _).mpr h,(map_plus g ge _ _ _).mpr s⟩

theorem map_star (h : star Q e x y) : star Q e (g.send x) (g.send y) := by
  refine ⟨(map_radial g ge _).mp h.1,(map_radial g ge _).mp h.2.1,?_⟩
  intro u ru
  obtain ⟨w,rfl⟩ := g.onto u
  apply ((g.respects _ _).symm.trans (h.2.2 w ((map_radial g ge _).mpr ru))).trans
  constructor
  · rintro ⟨c,t,n⟩
    have r := (map_opposite g ge e c).mp n
    rw [ge] at r
    exact ⟨_,(map_times g ge _ _ _).mp t,r⟩
  · rintro ⟨a,t,n⟩
    obtain ⟨c,rfl⟩ := g.onto a
    have s := map_opposite g ge e c
    rw [ge] at s
    exact ⟨c,(map_times g ge _ _ _).mpr t,s.mpr n⟩

theorem map_norm (h : SquareNorm Q e x y) : SquareNorm Q e (g.send x) (g.send y) := by
  obtain ⟨_,c,m⟩ := h
  exact ⟨_,map_star g ge c,(map_times g ge _ _ _).mp m⟩

end

variable (m : Mobile Q e f i) (g : Relabel Q Q) (ge : g.send e=e)
include m g ge

theorem map_mark (h : Mark Q e x) : g.send x=x := by
  obtain ⟨_,l,r,_⟩ := m.panel.toPanel
  obtain ⟨_,ho⟩ := r.origin
  refine h.induction (fun a => g.send a=a) (fun _ hz => l.zero_unique ((g.origin _).mp hz) hz) ?_
  intro a b _ ih step
  have next := (map_plus g ge _ _ _).mp step
  rw [ih,ge] at next
  exact l.single ho ((m.panel.plus_iff _ _ _).mp next) ((m.panel.plus_iff _ _ _).mp step)

theorem map_positive (h : Positive Q e t) : g.send t=t := by
  obtain ⟨d,a,⟨md,nd⟩,ma,p⟩ := h
  have sent := (map_times g ge _ _ _).mp p
  rw [map_mark m g ge md,map_mark m g ge ma.1] at sent
  exact PencilMoves.cancel_factor m.panel.incidence.rays nd
    ((m.panel.times_iff _ _ _).mp sent) ((m.panel.times_iff _ _ _).mp p)

theorem map_ball (ht : Positive Q e t) (h : Ball Q e x y t) :
    Ball Q e (g.send x) (g.send y) t := by
  rcases h with rfl|⟨d,a,w,b,sub,n,k,sum⟩
  · exact .inl rfl
  have add := (map_plus g ge _ _ _).mp sum
  rw [map_positive m g ge ht] at add
  exact .inr ⟨_,_,_,_,(map_plus g ge _ _ _).mp sub,map_norm g ge n,map_norm g ge k,add⟩

#print axioms map_plus
#print axioms map_times
#print axioms map_star
#print axioms map_positive
#print axioms map_ball
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
