import NativeProfileBridge

/-! The observable triple table gives an incidence correspondence without
assigning representatives. The three marks follow from finite drawings. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X Y Z : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {S : Z → Z → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y} {j k m : Z}
variable {t s : GaussianTerm}

def SameTable (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop) (a b c : Y) :=
  Covers Q e f i R a b c ∧ Covers R a b c Q e f i

def Compares (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop)
    (a b c : Y) (G : X → Y → Prop) :=
  Bridge Q R G ∧ G e a ∧ G f b ∧ G i c

theorem Compares.flip {G : X → Y → Prop} (g : Compares Q e f i R a b c G) :
    Compares R a b c Q e f i (Reverse G) :=
  ⟨g.1.flip,g.2.1,g.2.2.1,g.2.2.2⟩

theorem Covers.marks (g : Covers Q e f i R a b c) (h : Three Q e f i) (k : Three R a b c) :
    Matches Q e f i e R a b c a ∧ Matches Q e f i f R a b c b ∧ Matches Q e f i i R a b c c := by
  obtain ⟨_,moves,mirror,proj,_⟩ := h.ground
  obtain ⟨_,moves',mirror',proj',_⟩ := k.ground
  obtain ⟨o,ho⟩ := mirror.origin
  obtain ⟨v,hv⟩ := mirror'.origin
  have zero := g.draw h k (t:=.zero) (x:=o) (p:=v) ho hv
  have one := g.draw h k (t:=.one) (x:=e) (p:=a) rfl rfl
  have imag := g.draw h k (t:=.imag) (x:=i) (p:=c) rfl rfl
  exact ⟨⟨e,o,a,v,moves.on_axis one.1 ho,moves'.on_axis one.2.1 hv,one.2.2,zero.2.2⟩,
    ⟨o,e,v,a,moves.mark_from_projection proj (moves.unit_from_reflection mirror) ho,
      moves'.mark_from_projection proj' (moves'.unit_from_reflection mirror') hv,zero.2.2,one.2.2⟩,
    ⟨i,o,c,v,moves.on_axis imag.1 ho,moves'.on_axis imag.2.1 hv,imag.2.2,zero.2.2⟩⟩

def Correspond (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop) (a b c : Y) :=
  fun x p => Matches Q e f i x R a b c p

theorem SameTable.compare (g : SameTable Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) : Compares Q e f i R a b c (Correspond Q e f i R a b c) := by
  refine ⟨⟨g.1.point h k,?_,fun u v => g.1.incident h k u v⟩,g.1.marks h k⟩
  intro y
  obtain ⟨x,w⟩ := g.2.point k h y
  exact ⟨x,w.symm⟩

theorem SameTable.rows (g : SameTable Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) :
    ∀ (u : RowPoint Q e), ∃ v : RowPoint R a,
      (SameTests Q e f i u.first R a b c v.first ∧ SameTests Q e f i u.second R a b c v.second) ∧
      ∀ w : RowPoint R a, SameTests Q e f i u.first R a b c w.first →
        SameTests Q e f i u.second R a b c w.second → w=v := by
  intro u
  obtain ⟨p,L⟩ := g.1.total h u.first u.fst_axis
  obtain ⟨q,M⟩ := g.1.total h u.second u.snd_axis
  refine ⟨⟨p,q,L.2.1,M.2.1⟩,⟨L.2.2,M.2.2⟩,?_⟩
  intro w d f
  exact RowPoint.equal (L.unique k ⟨u.fst_axis,w.fst_axis,d⟩).symm
    (M.unique k ⟨u.snd_axis,w.snd_axis,f⟩).symm

/-- The pointwise matching condition can always be met over a finite
family. No evaluation function on all representatives is extracted. -/
theorem Covers.finite (g : Covers Q e f i R a b c) (h : Three Q e f i)
    (k : Three R a b c) (w : Nat → X) (n : Nat) :
    ∃ v : Nat → Y, (∀ m, m < n → Matches Q e f i (w m) R a b c (v m)) ∧
      ∀ r s, r < n → s < n → (Q (w r) (w s) ↔ R (v r) (v s)) := by
  obtain ⟨v,all⟩ := finite_witnesses
    (fun m y => Matches Q e f i (w m) R a b c y) (fun m => g.point h k (w m)) n
  exact ⟨v,all,fun r s lr ls => g.incident h k (all r lr) (all s ls)⟩

#print axioms Covers.marks
#print axioms SameTable.compare
#print axioms SameTable.rows
#print axioms Covers.finite
end Concise.NativeIncidenceDiagram.LocalBook.Profile
