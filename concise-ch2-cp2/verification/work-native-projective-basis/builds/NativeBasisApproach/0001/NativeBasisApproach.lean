import NativeBasisApproachBall
import NativeBasisIndex

/-! Test a relational stream on the marked indices. The limit comparison
uses the given representative stream and no choice of new witnesses. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open NativeIncidencePlane (Numeral)
variable {X : Type} {Q : X → X → Prop} {e f i : X}
variable {C : Nat → GaussianCode} {U : X → X → Prop} {V : Nat → X}
variable (h : Basic Q e f i)
include h

theorem later_order {n m : Nat} {j r : X} (hj : Numeral Q e f n j) (hr : Numeral Q e f m r) :
    Flow.Later Q e j r ↔ PointNatLE Q e f n m :=
  (later_iff h hj hr).trans (order_iff h n m).symm

variable (ind : Flow.Indexed Q e f i C U)
include ind

theorem fast_iff : Flow.FastGraph Q e U ↔ Fast Q e f C := by
  constructor
  · intro fast n r s nr ns
    obtain ⟨j,hj⟩ := h.number n
    obtain ⟨u,hu⟩ := h.number r
    obtain ⟨v,hv⟩ := h.number s
    obtain ⟨x,hx⟩ := draw h (C r)
    obtain ⟨y,hy⟩ := draw h (C s)
    obtain ⟨_,p,t,_,_⟩ := h.ground
    obtain ⟨_,ho⟩ := t.origin
    obtain ⟨k,step⟩ := p.sum_exists ho (numeral_radial hj) (.inl rfl)
    have hk : Numeral Q e f n.succ k := ⟨j,hj,step⟩
    exact (view_near h hx hy hk).mpr
      (fast j u v ((mark_iff_numeral h _).mpr ⟨_,hj⟩) ((mark_iff_numeral h _).mpr ⟨_,hu⟩)
        ((mark_iff_numeral h _).mpr ⟨_,hv⟩) ((later_order h hj hu).mpr nr)
        ((later_order h hj hv).mpr ns) x y ((ind hu x).mpr (complete h hx))
        ((ind hv y).mpr (complete h hy)) k ((h.panel.plus_iff _ _ _).mpr step))
  · intro rapid j u v mj mu mv ju jv x y hx hy k step
    obtain ⟨n,hj⟩ := (mark_iff_numeral h j).mp mj
    obtain ⟨r,hu⟩ := (mark_iff_numeral h u).mp mu
    obtain ⟨s,hv⟩ := (mark_iff_numeral h v).mp mv
    have hk : Numeral Q e f n.succ k := ⟨j,hj,(h.panel.plus_iff _ _ _).mp step⟩
    exact (view_near h (sound h ((ind hu x).mp hx)) (sound h ((ind hv y).mp hy)) hk).mp
      (rapid n r s ((later_order h hj hu).mp ju) ((later_order h hj hv).mp jv))

theorem end_iff (v : Realizes Q e f i C V) (x : X) :
    Flow.End Q e U x ↔ PointTends Q e f i V x := by
  constructor
  · intro lim c pos
    obtain ⟨t,dt⟩ := draw h c
    have enc := complete h dt
    obtain ⟨j,mj,tail⟩ := lim t ((positive_code h t).mpr ⟨c,pos,enc⟩)
    obtain ⟨N,hj⟩ := (mark_iff_numeral h j).mp mj
    refine ⟨N,?_⟩
    intro n late
    obtain ⟨r,hr⟩ := h.number n
    exact (ball_iff h enc (V n) x).mp
      (tail r ((mark_iff_numeral h r).mpr ⟨_,hr⟩)
        ((later_order h hj hr).mpr late) (V n) ((ind hr _).mpr (v n)))
  · intro lim t pos
    obtain ⟨c,pc,enc⟩ := (positive_code h t).mp pos
    obtain ⟨N,tail⟩ := lim c pc
    obtain ⟨j,hj⟩ := h.number N
    refine ⟨j,(mark_iff_numeral h j).mpr ⟨_,hj⟩,?_⟩
    intro r mr late u du
    obtain ⟨n,hr⟩ := (mark_iff_numeral h r).mp mr
    have same := view_single h (sound h (v n)) (sound h ((ind hr u).mp du))
    exact same ▸ (ball_iff h enc (V n) x).mpr (tail n ((later_order h hj hr).mp late))

#print axioms later_order
#print axioms fast_iff
#print axioms end_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
