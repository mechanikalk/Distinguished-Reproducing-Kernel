import NativeSeedIterationSquare

/-! Every returning mark exhibits an actual self-incidence at a grid
of two marks. The witnesses are found by two finite searches. Conversely
the sum of the two squares at such a grid is a returning mark. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel
open NativeIncidencePlane (Origin Grid Pairing Opposite)
open Projective (Mark plus)
variable {X : Type} {Q : X → X → Prop} {e f i a b v : X}
variable (h : ReciprocalPanel Q e f i)
include h

theorem mark_diagonal (ma : Mark Q e a) (mb : Mark Q e b) :
    ∃ z, Mark Q e z ∧ ∀ v, Grid Q e f a b v → Pairing Q e f v v z := by
  obtain ⟨_,ra,aa,_⟩ := h.ring.times _ _ ma.radial ma.radial
  obtain ⟨_,rb,bb,_⟩ := h.ring.times _ _ mb.radial mb.radial
  obtain ⟨_,_,s,_⟩ := h.ring.plus _ _ ra rb
  exact ⟨_,h.mark_add (h.mark_mul ma ma aa) (h.mark_mul mb mb bb) s,
    fun _ g => ⟨_,_,_,_,_,_,_,_,g,g,h.mark_fixed ma,h.mark_fixed mb,
      (h.times_iff _ _ _).mp aa,(h.times_iff _ _ _).mp bb,(h.plus_iff _ _ _).mp s⟩⟩

theorem return_iff_gap : NoReturn Q e ↔ SquareGap Q e f := by
  refine ⟨fun clean {_ _ _ _ _} mx my xx yy neg sum => ?_,h.no_return_of_gap⟩
  exact (h.return_iff_opposite.mp clean _ ((h.opposite_iff _ _).mpr neg))
    (h.mark_add (h.mark_mul mx mx ((h.times_iff _ _ _).mpr xx))
      (h.mark_mul my my ((h.times_iff _ _ _).mpr yy)) ((h.plus_iff _ _ _).mpr sum))

theorem mark_loop_return (ma : Mark Q e a) (mb : Mark Q e b)
    (g : Grid Q e f a b v) (hit : Q v v) :
    ∃ x o, Mark Q e x ∧ plus Q e x e o ∧ Origin Q o := by
  obtain ⟨x,mx,pair⟩ := h.mark_diagonal ma mb
  obtain ⟨o,ho,s⟩ := (h.toPanel.edge (pair _ g)).mp hit
  exact ⟨x,o,mx,(h.plus_iff _ _ _).mpr (h.moves.commute ho s),ho⟩

theorem return_iff_grids : NoReturn Q e ↔
    ∀ {a b v}, Mark Q e a → Mark Q e b → Grid Q e f a b v → ¬ Q v v := by
  refine ⟨fun clean {_ _ _} ma mb g hit => ?_,h.no_return_of_grids⟩
  obtain ⟨_,_,mx,s,ho⟩ := h.mark_loop_return ma mb g hit
  exact clean mx s ho

private theorem loop_test (ma : Mark Q e a) (mb : Mark Q e b) :
    (∃ v, Grid Q e f a b v ∧ Q v v) ∨ ¬ ∃ v, Grid Q e f a b v ∧ Q v v := by
  obtain ⟨x,mx,pair⟩ := h.mark_diagonal ma mb
  obtain ⟨_,rz,add,_⟩ := h.ring.plus _ _ h.ring.one mx.radial
  have s := (h.plus_iff _ _ _).mp add
  rcases h.moves.origin_split h.reflection rz with zero|nz
  · obtain ⟨v,g⟩ := h.moves.make _ _ ma.radial mb.radial
    exact .inl ⟨v,g,(h.toPanel.edge (pair _ g)).mpr ⟨_,zero,s⟩⟩
  · right
    rintro ⟨v,g,hit⟩
    obtain ⟨_,ho,t⟩ := (h.toPanel.edge (pair _ g)).mp hit
    exact nz (h.moves.single ho t s ▸ ho)

theorem loop_iff_return :
    (∃ a b v, Mark Q e a ∧ Mark Q e b ∧ Grid Q e f a b v ∧ Q v v) ↔
      ∃ x o, Mark Q e x ∧ plus Q e x e o ∧ Origin Q o := by
  refine ⟨fun ⟨_,_,_,ma,mb,g,q⟩ => h.mark_loop_return ma mb g q,?_⟩
  rintro ⟨x,o,mx,s,ho⟩
  obtain ⟨S,fin,all⟩ := h.finite_marks ho mx s
  let P := fun a b => ∃ v, Grid Q e f a b v ∧ Q v v
  have test (a) (sa : S a) : (∃ b, S b ∧ P a b) ∨ ¬ ∃ b, S b ∧ P a b := by
    rcases fin.find (P a) (fun b sb => h.loop_test ((all _).mp sa) ((all _).mp sb)) with g|none
    · exact .inl g
    · exact .inr fun ⟨_,sb,hb⟩ => none _ sb hb
  rcases fin.find (fun a => ∃ b, S b ∧ P a b) test with ⟨a,sa,b,sb,v,g,q⟩|none
  · exact ⟨a,b,v,(all _).mp sa,(all _).mp sb,g,q⟩
  · have clean : NoReturn Q e := h.no_return_of_grids (fun {_ _ v} ma mb g q =>
      none _ ((all _).mpr ma) ⟨_,(all _).mpr mb,v,g,q⟩)
    exact False.elim (clean mx s ho)

#print axioms mark_diagonal
#print axioms return_iff_gap
#print axioms mark_loop_return
#print axioms return_iff_grids
#print axioms loop_iff_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel
