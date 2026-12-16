import NativeLocalFactor
import NativeLocalStorage

/-! Apply the local checker to the proofs read from the stored state.
Every omitted address is returned by one instruction. The same marks
also realize the three previous proof archives. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Holds)
open NativeRelationSelection (orthogonal)
open Replay (project)
variable {X I : Type} {Q : X → X → Prop} {i : X} {u : PointState X (Bank I)}
  {k j : X → X → X} {cells : I → X → X} {q : Nat → PointState X (Bank I)} {s t : Bool}

def ReturnPair (k j : X → X → X) :=
  let Q := Incidence k
  ∃ e f i, Repairs Q e f i ∧ TransferBook.Witnesses Q e f k j

theorem return_iff (k j : X → X → X) : ReturnPair k j ↔ TransferBook.ReturnPair k j := by
  have eq := fun {e f i : X} => (repairs_joint (Q:=Incidence k) (e:=e) (f:=f) (i:=i)).trans
    TransferBook.repairs_iff.symm
  exact ⟨fun ⟨e,f,i,p,h⟩ => ⟨e,f,i,eq.mp p,h⟩,fun ⟨e,f,i,p,h⟩ => ⟨e,f,i,eq.mpr p,h⟩⟩

theorem return_point (k j : X → X → X) : ReturnPair k j ↔ PointPair k j :=
  (return_iff k j).trans (TransferBook.return_point k j)

theorem LocalChecked.replay (h : LocalChecked Q u) (i : X) (t : Task)
    (hp : Holds (meaning Q u.e u.f i) (start t)) (n : Nat) (hn : n<17) :
    meaning Q u.e u.f i n := by
  obtain ⟨_,_,_,book⟩ := h
  obtain ⟨_,_,_,_,_,_,proof⟩ := book t
  exact LocalCheck.sound proof _ (sound_rules _ _ _ _) hp n (List.mem_range.mpr hn)

def Realized (Q : X → X → Prop) (u : PointState X (Bank I)) (i : X) :=
  LocalChecked Q u ∧ TransferBook.Realized Q (project u) i ∧ Repairs Q u.e u.f i ∧
  Holds (meaning Q u.e u.f i) basis ∧
  ∀ a : Fin 17, a.val ∉ omitOne a ∧ Holds (meaning Q u.e u.f i) (omitOne a) ∧
    answer (some a)=[a.val] ∧ meaning Q u.e u.f i a.val

theorem LocalChecked.realized (h : LocalChecked Q u) (g : TransferBook.Realized Q (project u) i)
    (p : Holds (meaning Q u.e u.f i) basis) : Realized Q u i := by
  have all := h.replay i none p
  have ok : Repairs Q u.e u.f i := repairs_full.mpr (fun n => ⟨outside n,all n⟩)
  refine ⟨h,g,ok,p,fun a => ?_⟩
  have hp : Holds (meaning Q u.e u.f i) (omitOne a) :=
    fun n hn => all n ((omit_iff a n).mp hn).1
  exact ⟨fun hm => ((omit_iff _ _).mp hm).2 rfl,hp,(restores a).2,
    h.replay i (some a) hp a.val a.isLt⟩

theorem Realized.read (h : Realized Q u i) :
    Foundations Q u.e u.f ∧ IntegerSteps Q u.e u.f ∧ CodeAgreement Q u.e u.f ∧
    Journal.meaning Q u.e u.f i 26 ∧ Journal.meaning Q u.e u.f i 27 ∧
    Journal.meaning Q u.e u.f i 28 ∧ ¬ Box Q ∧ Fork Q := by
  obtain ⟨f,_,_,v,a,m,_⟩ := h.2.1.read
  have new := h.1.replay i none h.2.2.2.1
  have s : IntegerSteps Q u.e u.f := new 12 (by decide)
  exact ⟨f,s,s.code_arithmetic,v,a,m,new 14 (by decide),new 15 (by decide)⟩

def Carries (Q : X → X → Prop) (u : PointState X (Bank I)) :=
  ∃ a b, a≠b ∧ ∀ i, (Realized Q u i ↔ i=a ∨ i=b) ∧
    (Repairs Q u.e u.f i ↔ Realized Q u i)

theorem Stores.carries (h : Stores k j cells Q s t q) (n : Nat) : Carries Q (q n) := by
  obtain ⟨a,b,hne,ho⟩ := h.1.carries n
  have equiv (z) : Repairs Q (q n).e (q n).f z ↔ Realized Q (q n) z :=
    ⟨fun p => (h.local_checked n).realized ((ho z).2.mp (repairs_joint.mp p))
      (basis_iff.mpr p.ground),fun r => r.2.2.1⟩
  exact ⟨a,b,hne,fun z => ⟨⟨fun r => (ho z).1.mp r.2.1,
    fun g => (equiv z).mp (repairs_joint.mpr ((ho z).2.mpr ((ho z).1.mpr g)))⟩,equiv z⟩⟩

def FourBooks (l : Relabel (@orthogonal 2) Q) (q : Nat → PointState X (Bank I)) (n : Nat) :=
  TransferBook.ThreeBooks l (fun m => project (q m)) n ∧ PointCycle Q q n ∧ Carries Q (q n) ∧
  (∀ z, Reads Q (q n) (.inr z) (codes z)) ∧
  (∀ a b, ∃ v w, Stores v w (original (q n)).cell Q a b (fun m => q (n+m)) ∧
    ReturnPair v w ∧ Incidence v=Q ∧ Incidence w=Q)

theorem Stores.books (h : Stores k j cells Q s t q) (l : Relabel (@orthogonal 2) Q)
    (n : Nat) : FourBooks l q n := by
  refine ⟨h.1.books l n,h.cycle n,h.carries n,h.2.reads n,fun a b => ?_⟩
  obtain ⟨v,w,hs,hp,hv,hw⟩ := h.later n a b
  exact ⟨v,w,hs,(return_point _ _).mpr hp,hv,hw⟩

#print axioms ReturnPair
#print axioms LocalChecked.replay
#print axioms Realized.read
#print axioms Stores.carries
#print axioms Stores.books
end Concise.NativeIncidenceDiagram.LocalBook
