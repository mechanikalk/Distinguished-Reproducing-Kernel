import NativeTotalPairs

/-! Linked row and column motions reverse, compose and transfer under label transports. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
variable {X : Type} {Q M N D U V : X → X → Prop} {K : X → X → X → Prop}
variable {e a b x y : X}

theorem total_aligned_flip (h : Aligned Q x y) : Aligned Q y x := by
  obtain ⟨_,r,row⟩ := h
  rcases r with rfl|n
  · exact ⟨_,.inl rfl,fun t => (row t).symm⟩
  exact ⟨_,.inr (fun ⟨t,l,k⟩ => n ⟨t,k,(row t).mpr l⟩),fun _ => Iff.rfl⟩

theorem total_on_axis (m : LinkedPair K M N) (ea : M e a) (v : Aligned (Links K) a b) :
    Aligned (Links K) e b :=
  total_aligned_flip ((m.1.2.2 ea b).mpr (total_aligned_flip v))

theorem linked_reverse (m : LinkedPair K M N) : LinkedPair K (Reverse M) (Reverse N) := by
  have back {T} (g : LineMotion (Links K) T) : LineMotion (Links K) (Reverse T) :=
    ⟨g.2.1,g.1,fun h k => (g.2.2 h k).symm⟩
  exact ⟨back m.1,back m.2.1,fun r s z => ⟨(m.2.2 r s z).1.symm,(m.2.2 r s z).2.symm⟩⟩

theorem linked_join (m : LinkedPair K M N) (n : LinkedPair K U V) :
    LinkedPair K (Chain M U) (Chain N V) := by
  have join {T S} (h : LineMotion (Links K) T) (g : LineMotion (Links K) S) :
      LineMotion (Links K) (Chain T S) := by
    refine ⟨?_,?_,fun ⟨_,r,s⟩ k => (h.2.2 r k).trans (g.2.2 s k)⟩
    · intro x
      obtain ⟨a,r⟩ := h.1 x
      obtain ⟨_,s⟩ := g.1 a
      exact ⟨_,_,r,s⟩
    intro y
    obtain ⟨a,s⟩ := g.2.1 y
    obtain ⟨_,r⟩ := h.2.1 a
    exact ⟨_,_,r,s⟩
  refine ⟨join m.1 n.1,join m.2.1 n.2.1,?_⟩
  rintro _ _ _ _ ⟨_,r,u⟩ ⟨_,s,v⟩ z
  exact ⟨(m.2.2 r s z).1.trans (n.2.2 u v z).1,(m.2.2 r s z).2.trans (n.2.2 u v z).2⟩

theorem linked_transfer (t : Transport K D) (m : LinkedPair K M N) :
    LinkedPair K (Transported (Reverse D) M) (Transported (Reverse D) N) := by
  have b := Transport.links t
  have carry {T} (h : LineMotion (Links K) T) :
      LineMotion (Links K) (Transported (Reverse D) T) := by
    refine ⟨?_,?_,?_⟩
    · intro x
      obtain ⟨a,u⟩ := t.1 x
      obtain ⟨b,w⟩ := h.1 a
      obtain ⟨_,v⟩ := t.2.1 b
      exact ⟨_,a,b,u,w,v⟩
    · intro y
      obtain ⟨b,v⟩ := t.1 y
      obtain ⟨a,w⟩ := h.2.1 b
      obtain ⟨_,u⟩ := t.2.1 a
      exact ⟨_,a,b,u,w,v⟩
    rintro _ _ ⟨_,_,u,w,v⟩ k
    obtain ⟨j,kj⟩ := t.1 k
    exact ⟨fun z => four_aligned b.flip kj v
      ((h.2.2 w j).mp (four_aligned b kj u z)),
      fun z => four_aligned b.flip kj u ((h.2.2 w j).mpr (four_aligned b kj v z))⟩
  refine ⟨carry m.1,carry m.2.1,?_⟩
  rintro _ _ _ _ ⟨_,_,dx,r,du⟩ ⟨_,_,dy,s,dv⟩ z
  exact ⟨(t.2.2 dx dy z).trans ((m.2.2 r s z).1.trans (t.2.2 du dv z).symm),
    (t.2.2 dy dx z).trans ((m.2.2 r s z).2.trans (t.2.2 dv du z).symm)⟩

theorem total_orbit_transfer (t : Transport K D) (xv : D x a) (yv : D y b)
    (r : ∃ M N, LinkedPair K M N ∧ M e a) (s : ∃ M N, LinkedPair K M N ∧ M e b) :
    ∃ M N, LinkedPair K M N ∧ M x y := by
  obtain ⟨_,_,m,ea⟩ := r
  obtain ⟨_,_,n,eb⟩ := s
  exact ⟨_,_,linked_transfer t (linked_join (linked_reverse m) n),a,b,xv,⟨e,ea,eb⟩,yv⟩

#print axioms total_aligned_flip
#print axioms total_on_axis
#print axioms linked_reverse
#print axioms linked_join
#print axioms linked_transfer
#print axioms total_orbit_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
