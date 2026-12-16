import NativeBasisBase

/-! The order on marked points is the reflexive closure of advancing
by a positive mark. Compare it to the order of the numeral inputs by
advancing two readings together. No multiplication or limit is used. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open NativeIncidencePlane (Numeral Plus)
variable {X : Type} {Q : X → X → Prop} {e f i j r : X} {n m : Nat}
variable (h : Basic Q e f i)
include h

theorem mark_iff_numeral (x : X) :
    Projective.Mark Q e x ↔ ∃ n, Numeral Q e f n x :=
  (h.panel.axis_marks x).trans
    ⟨Axis.Mark.numeral,fun ⟨_,key⟩ => Axis.Mark.of_numeral key⟩

theorem later_iff (keyA : Numeral Q e f n j) (keyB : Numeral Q e f m r) :
    Flow.Later Q e j r ↔ n ≤ m := by
  obtain ⟨_,p,t,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := t.origin
  constructor
  · rintro ⟨k,mk,add⟩
    have advance := ((h.panel.axis_marks _).mp mk).induction
      (fun u => ∃ v l, Plus Q e f j u v ∧ Numeral Q e f l v ∧ n ≤ l)
      (fun _ hz => ⟨j,n,p.plus_zero (numeral_radial keyA) hz,keyA,.refl⟩) (by
        rintro _ _ _ ⟨v,l,s,kv,le⟩ inc
        obtain ⟨w,next⟩ := p.sum_exists ho s.1 (.inl rfl)
        exact ⟨w,l.succ,p.transport ho s inc next,⟨v,kv,next⟩,.step le⟩)
    obtain ⟨_,_,s,kv,le⟩ := advance
    have eq := p.single ho s ((h.panel.plus_iff _ _ _).mp add)
    exact (Axis.numeral_iff h.frame kv keyB).mp eq ▸ le
  · intro le
    induction le generalizing r with
    | refl =>
      obtain rfl := (Axis.numeral_iff h.frame keyA keyB).mpr rfl
      exact ⟨o,(h.panel.axis_marks _).mpr (Axis.Mark.zero ho),
        (h.panel.plus_iff _ _ _).mpr (p.plus_zero (numeral_radial keyA) ho)⟩
    | step _ ih =>
      obtain ⟨_,prev,inc⟩ := keyB
      obtain ⟨_,mk,s⟩ := ih prev
      have km := (h.panel.axis_marks _).mp mk
      obtain ⟨w,next⟩ := p.sum_exists ho km.radial (.inl rfl)
      exact ⟨w,(h.panel.axis_marks _).mpr (km.step next),
        (h.panel.plus_iff _ _ _).mpr (p.transport ho ((h.panel.plus_iff _ _ _).mp s) next inc)⟩

theorem order_iff (n m : Nat) : PointNatLE Q e f n m ↔ n ≤ m := by
  constructor
  · rintro ⟨_,dx,_,dy,eq|⟨l,k,dk,s⟩⟩
    · exact Nat.le_of_eq ((Axis.numeral_iff h.frame dx dy).mp eq)
    · exact (later_iff h dx dy).mp
        ⟨k,(mark_iff_numeral h _).mpr ⟨l.succ,dk⟩,(h.panel.plus_iff _ _ _).mpr s⟩
  · intro le
    obtain ⟨x,dx⟩ := h.number n
    obtain ⟨y,dy⟩ := h.number m
    obtain ⟨k,mk,s⟩ := (later_iff h dx dy).mpr le
    obtain ⟨l,dk⟩ := (mark_iff_numeral h _).mp mk
    have sum := (h.panel.plus_iff _ _ _).mp s
    refine ⟨x,dx,y,dy,?_⟩
    cases l with
    | zero =>
      have p := h.panel.moves
      exact .inl (p.single dk (p.plus_zero (numeral_radial dx) dk) sum)
    | succ l => exact .inr ⟨l,k,dk,sum⟩

theorem trace_iff {Y : Type} {z : Y} {next : Y → Y} (seq : Nat → Y)
    (first : seq 0=z) (step : ∀ n, next (seq n)=seq n.succ)
    (key : Numeral Q e f n j) (y : Y) :
    Projective.RecGraph Q e z (fun _ a b => next a=b) j y ↔ y=seq n := by
  constructor
  · intro g
    have known := g.induction (fun a b => ∃ k, Numeral Q e f k a ∧ b=seq k)
      (fun _ o => ⟨0,o,first.symm⟩) (by
        rintro a b u v _ ⟨k,kn,rfl⟩ inc act
        exact ⟨k.succ,⟨a,kn,(h.panel.plus_iff _ _ _).mp inc⟩,act.symm.trans (step k)⟩)
    obtain ⟨_,kn,eq⟩ := known
    exact (Axis.numeral_iff h.frame kn key).mp rfl ▸ eq
  · rintro rfl
    refine Nat.rec (motive := fun k => ∀ {a}, Numeral Q e f k a →
      Projective.RecGraph Q e z (fun _ b c => next b=c) a (seq k)) ?_ ?_ n key
    · intro a ho
      rw [first]
      exact Projective.RecGraph.zero ho
    · rintro k ih b ⟨a,kn,inc⟩
      exact (ih kn).next ((h.panel.plus_iff _ _ _).mpr inc) (step k)

#print axioms mark_iff_numeral
#print axioms later_iff
#print axioms order_iff
#print axioms trace_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
