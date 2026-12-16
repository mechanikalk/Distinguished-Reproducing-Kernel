import NativeFlowIndex
import NativeFlowTolerance
import NativeFlowLimit

/-! A sequence is a relation on marked indices. To compare two terms
we draw only those two values. The limit condition tests each value in
a tail, without selecting representatives for the entire sequence. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open NativeIncidencePlane (Numeral)
open Projective (Mark plus)
variable {X : Type} {Q : X → X → Prop}
variable {e f i : X} {C : Nat → GaussianCode} {U : X → X → Prop}

def FastGraph (Q : X → X → Prop) (e : X) (U : X → X → Prop) :=
  ∀ j r s, Mark Q e j → Mark Q e r → Mark Q e s → Later Q e j r → Later Q e j s →
    ∀ x y, U r x → U s y → ∀ k, plus Q e j e k → Near Q e x y k

def End (Q : X → X → Prop) (e : X) (U : X → X → Prop) (x : X) :=
  ∀ t, Positive Q e t → ∃ j, Mark Q e j ∧
    ∀ r, Mark Q e r → Later Q e j r → ∀ u, U r u → Ball Q e u x t

namespace Indexed
variable (h : Three Q e f i) (ind : Indexed Q e f i C U)
include h ind

theorem fast_iff : FastGraph Q e U ↔ RapidCode Q e f C := by
  constructor
  · intro fast n r s nr ns
    obtain ⟨j,hj⟩ := CodeDraw.number h n
    obtain ⟨u,hu⟩ := CodeDraw.number h r
    obtain ⟨v,hv⟩ := CodeDraw.number h s
    obtain ⟨x,hx⟩ := encode h (C r)
    obtain ⟨y,hy⟩ := encode h (C s)
    obtain ⟨_,p,t,_,_⟩ := h.ground
    obtain ⟨_,ho⟩ := t.origin
    obtain ⟨k,step⟩ := p.sum_exists ho (numeral_radial hj) (.inl rfl)
    have hk : Numeral Q e f n.succ k := ⟨j,hj,step⟩
    exact (near_iff h hx hy hk).mpr
      (fast j u v (Seed.numeral_mark h hj) (Seed.numeral_mark h hu) (Seed.numeral_mark h hv)
        ((later_iff h hj hu).mpr nr) ((later_iff h hj hv).mpr ns) x y
        ((ind hu x).mpr hx) ((ind hv y).mpr hy) k ((projective_plus h _ _ _).mpr step))
  · intro rapid j u v mj mu mv ju jv x y hx hy k step
    obtain ⟨n,hj⟩ := (mark_iff_numeral h j).mp mj
    obtain ⟨r,hu⟩ := (mark_iff_numeral h u).mp mu
    obtain ⟨s,hv⟩ := (mark_iff_numeral h v).mp mv
    have hk : Numeral Q e f n.succ k := ⟨j,hj,(projective_plus h _ _ _).mp step⟩
    exact (near_iff h ((ind hu x).mp hx) ((ind hv y).mp hy) hk).mp
      (rapid n r s ((later_iff h hj hu).mp ju) ((later_iff h hj hv).mp jv))

theorem end_iff (x : X) : End Q e U x ↔ Tends Q e f i C x := by
  constructor
  · intro lim c pos
    obtain ⟨t,enc⟩ := encode h c
    obtain ⟨j,mj,tail⟩ := lim t ((positive_code h t).mpr ⟨c,pos,enc⟩)
    obtain ⟨N,hj⟩ := (mark_iff_numeral h j).mp mj
    refine ⟨N,?_⟩
    intro n late u draw
    obtain ⟨r,hr⟩ := CodeDraw.number h n
    exact (ball_iff h enc u x).mp
      (tail r (Seed.numeral_mark h hr) ((later_iff h hj hr).mpr late) u ((ind hr u).mpr draw))
  · intro lim t pos
    obtain ⟨c,pc,enc⟩ := (positive_code h t).mp pos
    obtain ⟨N,tail⟩ := lim c pc
    obtain ⟨j,hj⟩ := CodeDraw.number h N
    refine ⟨j,Seed.numeral_mark h hj,?_⟩
    intro r mr late u draw
    obtain ⟨n,hr⟩ := (mark_iff_numeral h r).mp mr
    exact (ball_iff h enc u x).mpr
      (tail n ((later_iff h hj hr).mp late) u ((ind hr u).mp draw))

#print axioms FastGraph
#print axioms End
#print axioms fast_iff
#print axioms end_iff
end Indexed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
