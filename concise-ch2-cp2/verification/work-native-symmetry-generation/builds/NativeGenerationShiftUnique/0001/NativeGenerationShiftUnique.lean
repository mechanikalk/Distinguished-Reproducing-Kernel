import NativeGenerationShiftCore

/-! The four probes also force the row of any proposed sum. For two
arbitrary inputs use the two crossings to replace each input by one
with a vanishing second reading. The other two readings transport back. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop} {T U : X → X → X → Prop}
variable {e f o x y z k l u v w : X}

theorem slides_of_reversible (p : ∃ o, Origin Q o) (r : Reversible Q T) : Slides Q := by
  obtain ⟨o,ho⟩ := p
  intro k nk x y same
  let M := fun u v => ∃ t, T x t u ∧ T y t v
  refine ⟨M,⟨⟨?_,?_,?_⟩,?_⟩,o,(r.zero ho x).2,(r.zero ho y).2⟩
  · intro u
    obtain ⟨t,ht⟩ := r.onto x u
    obtain ⟨v,hv⟩ := r.total y t
    exact ⟨v,t,ht,hv⟩
  · intro v
    obtain ⟨t,ht⟩ := r.onto y v
    obtain ⟨u,hu⟩ := r.total x t
    exact ⟨u,t,hu,ht⟩
  · rintro j _ _ _ _ nj ⟨_,a,b⟩ ⟨_,c,d⟩
    exact ⟨fun eq => r.compatible nj ident (r.back nj a c eq) b d,
      fun eq => r.compatible nj ident (r.back nj b d eq) a c⟩
  · rintro _ _ ⟨_,a,b⟩
    exact r.compatible nk same ident a b

theorem slides_of_motion (m : Movements Q e) (p : Seed.Incidence Q e f) : Slides Q := by
  obtain ⟨_,r⟩ := m.shifts
  exact slides_of_reversible p.origin r

theorem slides_iff (p : ∃ o, Origin Q o) (four : Four Q) :
    Slides Q ↔ ∃ T, Reversible Q T :=
  ⟨fun s => reversible_of_origin p s four,fun ⟨_,r⟩ => slides_of_reversible p r⟩

private theorem read_row (h : SameRow Q x y) : Same Q k x y := fun t _ => h t

private theorem pass {a b c d j : X} (h : ProbeSum Q T) (g : ProbeSum Q U)
    (nj : ¬ Origin Q j) (left : Same Q j x a) (right : Same Q j y b)
    (s : T x y z) (t : U x y w) (s' : T a b c) (t' : U a b d)
    (rows : SameRow Q c d) : Same Q j z w :=
  link (h.compatible nj left right s s') (link (read_row rows)
    (flip (g.compatible nj left right t t')))

theorem sum_rows (p : ∃ o, Origin Q o) (four : Four Q)
    (h : ProbeSum Q T) (g : ProbeSum Q U) (s : T x y z) (t : U x y w) :
    SameRow Q z w := by
  obtain ⟨o,ho⟩ := p
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,cd,ac,ad,bc,bd⟩ := four
  obtain ⟨u,xu,uo⟩ := ab x o
  obtain ⟨v,yv,vo⟩ := cd y o
  obtain ⟨_,s₀⟩ := h.total u v
  obtain ⟨_,t₀⟩ := g.total u v
  have self (j : X) : SameRow Q j j := fun _ => Iff.rfl
  have rows := bd (pass h g hb uo ident s₀ t₀ (h.zero ho v).1 (g.zero ho v).1 (self v))
    (pass h g hd ident vo s₀ t₀ (h.zero ho u).2 (g.zero ho u).2 (self u))
  obtain ⟨_,s₁⟩ := h.total u y
  obtain ⟨_,t₁⟩ := g.total u y
  have r₁ := bc (pass h g hb uo ident s₁ t₁ (h.zero ho y).1 (g.zero ho y).1 (self y))
    (pass h g hc ident yv s₁ t₁ s₀ t₀ rows)
  obtain ⟨_,s₂⟩ := h.total x v
  obtain ⟨_,t₂⟩ := g.total x v
  have r₂ := ad (pass h g ha xu ident s₂ t₂ s₀ t₀ rows)
    (pass h g hd ident vo s₂ t₂ (h.zero ho x).2 (g.zero ho x).2 (self x))
  exact ac (pass h g ha xu ident s t s₁ t₁ r₁) (pass h g hc ident yv s t s₂ t₂ r₂)

theorem intrinsic_single (p : ∃ o, Origin Q o) (four : Four Q)
    (s : IntrinsicSum Q x y z) (t : IntrinsicSum Q x y w) : SameRow Q z w := by
  obtain ⟨_,h,g⟩ := s
  obtain ⟨_,l,r⟩ := t
  exact sum_rows p four h l g r

theorem intrinsic_reversible (p : ∃ o, Origin Q o) (slides : Slides Q) (four : Four Q) :
    Reversible Q (IntrinsicSum Q) := by
  obtain ⟨T,h⟩ := reversible_of_origin p slides four
  have fromT {x y z : X} (g : T x y z) : IntrinsicSum Q x y z := ⟨_,h.toProbeSum,g⟩
  refine ⟨⟨fun x y => (h.total x y).imp fun _ => fromT,
    fun ho x => ⟨fromT (h.zero ho x).1,fromT (h.zero ho x).2⟩,?_⟩,
    fun x z => (h.onto x z).imp fun _ => fromT,?_⟩
  · intro k x u y v z w nk sx sy s t
    obtain ⟨_,a⟩ := h.total x y
    obtain ⟨_,b⟩ := h.total u v
    exact link (read_row (intrinsic_single p four s (fromT a)))
      (link (h.compatible nk sx sy a b) (read_row (intrinsic_single p four (fromT b) t)))
  · intro k x y z u v nk s t same
    obtain ⟨_,a⟩ := h.total x y
    obtain ⟨_,b⟩ := h.total x u
    exact h.back nk a b (link (read_row (intrinsic_single p four (fromT a) s))
      (link same (read_row (intrinsic_single p four t (fromT b)))))

#print axioms slides_of_motion
#print axioms slides_iff
#print axioms sum_rows
#print axioms intrinsic_single
#print axioms intrinsic_reversible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
