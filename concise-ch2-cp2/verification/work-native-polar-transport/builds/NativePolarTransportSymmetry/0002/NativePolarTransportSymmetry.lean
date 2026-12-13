import NativePolarTransportRegenerate

/-! A correspondence preserving one table also preserves the partner.
For correspondences with no closure requirement we temporarily allow
equivalent representatives, transfer this enlarged action and restrict
the resulting label comparison to the original pairs. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation
variable {X Y : Type} {Q S : X → X → Prop} {π : Y → X}
variable {e f o i : X} {u v : Y} {K L : X → X → X → Prop}

namespace Lift
variable (l : Lift Q e π)
include l

theorem kernel_rows : SameRow (KernelEdges (Table K π)) u v ↔
    SameRow (KernelEdges K) (π u) (π v) :=
  l.every fun _ => ⟨fun h => l.kernel_edges.symm.trans (h.trans l.kernel_edges),
    fun h => l.kernel_edges.trans (h.trans l.kernel_edges.symm)⟩

theorem transport_iff : Transport (Table K π) (Pull S π) ↔ Transport K S := by
  refine ⟨fun t => ?_,l.pull_transport⟩
  have g := l.push_transport t
  have eq {x y} : Push π (Pull S π) x y ↔ S x y := by
    obtain ⟨_,rfl⟩ := l.onto x
    obtain ⟨_,rfl⟩ := l.onto y
    exact ⟨fun ⟨_,_,h,k,m⟩ => h ▸ k ▸ (show S _ _ from m),fun h => ⟨_,_,rfl,rfl,h⟩⟩
  exact ⟨fun x => (g.1 x).imp fun _ => eq.mp,fun y => (g.2.1 y).imp fun _ => eq.mp,
    fun sx sy => g.2.2 (eq.mpr sx) (eq.mpr sy)⟩

theorem action_iff : TableAction (Table K π) (Pull S π) ↔ TableAction K S := by
  constructor
  · intro t
    have g := l.transport_iff.mp (table_transport t)
    refine ⟨g.1,g.2.1,?_,g.2.2⟩
    intro x y a b r s m
    obtain ⟨_,rfl⟩ := l.onto x
    obtain ⟨_,rfl⟩ := l.onto y
    obtain ⟨_,rfl⟩ := l.onto a
    obtain ⟨_,rfl⟩ := l.onto b
    exact t.respects (l.kernel_rows.mpr r) (l.kernel_rows.mpr s) m
  · intro t
    have g := l.pull_transport (table_transport t)
    exact ⟨g.1,g.2.1,fun r s => t.respects (l.kernel_rows.mp r) (l.kernel_rows.mp s),g.2.2⟩
end Lift

theorem change_transport (p : ReciprocalPanel Q e f i) (fresh : NoReturn Q e)
    (b : Bool) (k : Agree K (Dual Q e b)) (d : Bool) (l : Agree L (Dual Q e d))
    (t : Transport K S) : Transport L S := by
  let R := fun x y => ∃ u v, SameRow Q x u ∧ SameRow Q y v ∧ S u v
  have inc {x y} (s : S x y) : R x y := ⟨x,y,fun _ => Iff.rfl,fun _ => Iff.rfl,s⟩
  have eq : KeepsLabels K (SameRow Q) := (action_of_pair p b k p.identity).compares
  have act : TableAction K R := by
    refine ⟨fun x => (t.1 x).imp fun _ => inc,fun y => (t.2.1 y).imp fun _ => inc,?_,?_⟩
    · rintro _ _ _ _ m n ⟨_,_,r,s,h⟩
      have u := (label_rows p b k _ _).mp m
      have v := (label_rows p b k _ _).mp n
      exact ⟨_,_,fun z => (u z).symm.trans (r z),fun z => (v z).symm.trans (s z),h⟩
    · rintro _ _ _ _ ⟨_,_,r,s,h⟩ ⟨_,_,r',s',h'⟩ z
      exact (eq r r' z).trans ((t.2.2 h h' z).trans (eq s s' z).symm)
  have carried := (same_actions p fresh b k d l).mp act
  exact ⟨t.1,t.2.1,fun sx sy => carried.compares (inc sx) (inc sy)⟩

theorem Partners.actions (h : Partners K L e f o) (S : X → X → Prop) :
    TableAction K S ↔ TableAction L S := by
  obtain ⟨p,a,c,k,t⟩ := partners_iff.mp h
  have l := flag_lift p
  have d := flag_drawing p a c
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  have g {J : X → X → X → Prop} := l.dual_agree p (K:=J) (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a
  exact l.action_iff.symm.trans ((same_actions m.panel (m.panel.no_return m.bootstrap.clean)
    true ((g true).mpr k) false ((g false).mpr t)).trans l.action_iff)

theorem Partners.transports (h : Partners K L e f o) (S : X → X → Prop) :
    Transport K S ↔ Transport L S := by
  obtain ⟨p,a,c,k,t⟩ := partners_iff.mp h
  have l := flag_lift p
  have d := flag_drawing p a c
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  have g {J : X → X → X → Prop} := l.dual_agree p (K:=J) (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a
  have fr : NoReturn _ _ := m.panel.no_return m.bootstrap.clean
  exact l.transport_iff.symm.trans (Iff.trans
    ⟨change_transport m.panel fr true ((g true).mpr k) false ((g false).mpr t),
     change_transport m.panel fr false ((g false).mpr t) true ((g true).mpr k)⟩ l.transport_iff)

#print axioms Lift.kernel_rows
#print axioms Lift.transport_iff
#print axioms Lift.action_iff
#print axioms change_transport
#print axioms Partners.actions
#print axioms Partners.transports
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
