import NativeTableResponseFirst

/-! Cubing the compact form preserves exactly the same correspondences.
To recover the uncubed form, close a correspondence under equivalent
rows on the flags, then restrict its comparisons to the given pairs. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation
variable {X : Type} {Q S : X → X → Prop} {K : X → X → X → Prop} {e f i o : X}

theorem first_panel (p : ReciprocalPanel Q e f i) (clear : ∀ x, ¬ Q x x)
    (k : Agree K (Dual Q e true)) (t : Transport K S) :
    Transport (Projective.form Q e true) S := by
  let R := fun x y => ∃ u v, SameRow Q x u ∧ SameRow Q y v ∧ S u v
  have inc {x y} (s : S x y) : R x y := ⟨x,y,fun _ => Iff.rfl,fun _ => Iff.rfl,s⟩
  have eq : KeepsLabels K (SameRow Q) := (action_of_pair p true k p.identity).compares
  have act : TableAction K R := by
    refine ⟨fun x => (t.1 x).imp fun _ => inc,fun y => (t.2.1 y).imp fun _ => inc,?_,?_⟩
    · rintro _ _ _ _ m n ⟨_,_,r,s,h⟩
      have u := (label_rows p true k _ _).mp m
      have v := (label_rows p true k _ _).mp n
      exact ⟨_,_,fun z => (u z).symm.trans (r z),fun z => (v z).symm.trans (s z),h⟩
    · rintro _ _ _ _ ⟨_,_,r,s,h⟩ ⟨_,_,r',s',h'⟩ z
      exact (eq r r' z).trans ((t.2.2 h h' z).trans (eq s s' z).symm)
  have pair := pair_of_action p clear true k act
  exact ⟨t.1,t.2.1,fun sx sy _ => (p.form_iff _ _ _ _).trans
    ((Flow.move_form pair (inc sx) (inc sy)).trans (p.form_iff _ _ _ _).symm)⟩

theorem first_motions (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (eq : Agree K (Dual Q e true)) :
    let J := Projective.form Q e true
    (∀ S, Transport K S ↔ Transport J S) ∧ (∀ S, TableAction K S ↔ TableAction J S) := by
  let J := Projective.form Q e true
  have tr (S) : Transport K S ↔ Transport J S := by
    constructor
    · intro t
      have l := flag_lift p
      have d := flag_drawing p a c
      have m := (planar_iff.mp d.plane).mobile d.spine.origin
      have k := (l.dual_agree p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a true).mpr eq
      have r := first_panel m.panel m.bootstrap.clean k (l.pull_transport t)
      apply l.transport_iff.mp
      refine ⟨r.1,r.2.1,fun sx sy z => ?_⟩
      exact (l.form p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a true).symm.trans
        ((r.2.2 sx sy z).trans
          (l.form p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a true))
    · intro t
      refine ⟨t.1,t.2.1,fun sx sy z => (eq _ _ _).trans (Iff.trans ?_ (eq _ _ _).symm)⟩
      exact exists_congr fun w => and_congr (t.2.2 sx sy w) Iff.rfl
  have g : Equivalent (KernelEdges K) (KernelEdges J) :=
    fun x y => (eq.edges x y).trans ((dual_edges p a c x y).symm.trans (first_edges p a x y))
  refine ⟨tr,fun S => ?_⟩
  constructor
  · intro h
    exact ⟨h.total,h.onto,fun r s => h.respects ((g.row _ _).mpr r) ((g.row _ _).mpr s),
      ((tr S).mp (table_transport h)).2.2⟩
  · intro h
    exact ⟨h.total,h.onto,fun r s => h.respects ((g.row _ _).mp r) ((g.row _ _).mp s),
      ((tr S).mpr (table_transport h)).2.2⟩

#print axioms first_panel
#print axioms first_motions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
