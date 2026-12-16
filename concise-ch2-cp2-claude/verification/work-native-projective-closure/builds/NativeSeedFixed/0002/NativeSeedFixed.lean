import NativeSeedReturn
import NativeSeedIterationLoop

/-! Nonempty fixed tables of the raw reconstruction. The coherence
requirement concerns only labels of constant rows. Ordinary entries
need not be assumed functional or even total. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (Mark exponent)
variable {K : X → X → X → Prop}

def Populated (K : X → X → X → Prop) := ∃ x y z, K x y z

structure Closed (K : X → X → X → Prop) : Prop where
  unique : ∀ {o u e a}, ConstantRow K o e → ConstantRow K u a → e=a
  geometry : ∀ o e, ConstantRow K o e → ∃ f i, Geometric (TableEdges K) e f i
  fixed : Agree K (Recompute K)

def Clear (Q : X → X → Prop) (e : X) :=
  ∀ x a, Mark Q e a → Projective.pairing Q e x x a → ¬ Q x x

theorem ReciprocalPanel.clear_iff (h : ReciprocalPanel Q e f i) : Clear Q e ↔ NoReturn Q e := by
  constructor
  · intro ok
    apply h.return_iff_grids.mpr
    intro a b x ma mb grid
    obtain ⟨y,my,p⟩ := h.mark_diagonal ma mb
    exact ok x y my ((h.pairing_iff _ _ _).mpr (p x grid))
  · intro clean x a ma pair hit
    have opp := (h.toPanel.edge ((h.pairing_iff _ _ _).mp pair)).mp hit
    exact h.return_iff_opposite.mp clean a ((h.opposite_iff _ _).mpr opp) ma

theorem ReciprocalPanel.clean_unit (h : ReciprocalPanel Q e f i) (clean : NoReturn Q e) :
    ¬ Q e e := by
  obtain ⟨_,ho⟩ := h.reflection.origin
  have pair := h.column ho (h.moves.on_axis (.inl rfl) ho) (.inl rfl)
  exact (h.clear_iff.mpr clean) e e h.mark_unit ((h.pairing_iff _ _ _).mpr pair)

theorem Closed.replay (c : Closed K) (row : ConstantRow K o e)
    (h : ReciprocalPanel (TableEdges K) e f i) (sign : Bool) (ok : SignAt K e sign) :
    Agree K (Dual (TableEdges K) e sign) := by
  intro x y z
  refine ⟨?_,fun hit => (c.fixed _ _ _).mpr ⟨_,_,_,row,ok,hit⟩⟩
  intro hit
  obtain ⟨w,a,b,k,chosen,d⟩ := (c.fixed x y z).mp hit
  have eq := c.unique k row
  subst a
  rcases h.unit_split with loop | clear
  · obtain ⟨p,pair⟩ := h.moves.pairing_exists h.reflection h.projection x y
    have read := (h.column_graph pair b z).mp d
    have entry := (c.fixed p e z).mpr ⟨_,_,_,row,chosen,read⟩
    exact (h.column_graph pair sign z).mpr
      (ok.2 loop p z (PencilMoves.gram_axis pair) entry)
  · have both := (chosen.1 clear).symm.trans (ok.1 clear)
    have equal : b=sign := by
      cases b <;> cases sign
      · rfl
      · exact (both.mp rfl).symm
      · exact both.mpr rfl
      · rfl
    exact equal ▸ d

theorem fixed_iff : Generated K ↔ Closed K ∧ Populated K := by
  constructor
  · intro gen
    obtain ⟨e,f,i,r⟩ := generated_iff.mp gen
    obtain ⟨o,row⟩ := (r.unit e).mpr rfl
    refine ⟨⟨fun k l => ((r.unit _).mp ⟨_,k⟩).trans ((r.unit _).mp ⟨_,l⟩).symm,
      ?_,r.again⟩,o,e,e,row e⟩
    intro w a k
    have eq := (r.unit a).mp ⟨w,k⟩
    exact ⟨f,i,eq.symm ▸ r.geometry⟩
  · rintro ⟨c,x,y,z,hit⟩
    obtain ⟨o,e,b,row,ok,_⟩ := (c.fixed x y z).mp hit
    obtain ⟨f,i,g⟩ := c.geometry o e row
    exact ⟨_,e,f,i,b,g,c.replay row (geometric_iff.mp g) b ok⟩

theorem closed_values (c : Closed K) (pop : Populated K) :
    ∃ e f i, Recognized K e f i ∧ Recovery (TableEdges K) e f ∧
      (∀ x y, AxisValue (TableEdges K) e (K x y)) ∧
      (Clear (TableEdges K) e ↔ ∀ a x, Radial (TableEdges K) e a → Mark (TableEdges K) e x →
        AxisValue (TableEdges K) e (exponent (TableEdges K) e a x)) := by
  obtain ⟨e,f,i,r,_,recov⟩ := bootstrap (fixed_iff.mpr ⟨c,pop⟩)
  have h := geometric_iff.mp r.geometry
  obtain ⟨b,hb⟩ := r.sign
  have replay := r.replay b hb
  refine ⟨e,f,i,r,recov,?_,h.clear_iff.trans recov.powers⟩
  intro x y
  obtain ⟨z,rz,d,one⟩ := h.dual_value b x y
  exact ⟨z,rz,(replay _ _ _).mpr d,fun w j => one w ((replay _ _ _).mp j)⟩

theorem null_closed : Closed (fun (_ _ _ : X) => False) :=
  ⟨fun {o _ _ _} k => False.elim (k o),fun o _ k => False.elim (k o),
    fun _ _ _ => ⟨False.elim,fun ⟨o,_,_,k,_⟩ => k o⟩⟩

#print axioms fixed_iff
#print axioms closed_values
#print axioms null_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
