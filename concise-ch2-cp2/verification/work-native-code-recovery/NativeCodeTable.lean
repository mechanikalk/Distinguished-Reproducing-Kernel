import NativeCodeOrbitGroup
import NativeCodeWhole

/-! A state lists the positions of all nine sites. The kernel is
calculated by comparing every pair in that list. Finite tabulation
allows literal equality of the extracted kernels without funext. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
namespace Orbit
open Whole (Symmetry Complete Exact Invariant Reads)

structure Nine (V : Type) where
  o : V
  a0 : V
  a1 : V
  a2 : V
  a3 : V
  b0 : V
  b1 : V
  b2 : V
  b3 : V

variable {V : Type}

def Nine.get (v : Nine V) : Pt → V
  | .origin => v.o
  | .A .p0 => v.a0
  | .A .p1 => v.a1
  | .A .p2 => v.a2
  | .A .p3 => v.a3
  | .B .p0 => v.b0
  | .B .p1 => v.b1
  | .B .p2 => v.b2
  | .B .p3 => v.b3

def fill (f : Pt → V) : Nine V :=
  ⟨f .origin,f (.A .p0),f (.A .p1),f (.A .p2),f (.A .p3),
   f (.B .p0),f (.B .p1),f (.B .p2),f (.B .p3)⟩

theorem get_fill (f : Pt → V) (x : Pt) : (fill f).get x=f x := by
  cases x <;> repeat' (first | rfl | rename_i t; cases t)

theorem Nine.equal {u v : Nine V} (h : ∀ x, u.get x=v.get x) : u=v := by
  cases u
  cases v
  cases h .origin
  cases h (.A .p0)
  cases h (.A .p1)
  cases h (.A .p2)
  cases h (.A .p3)
  cases h (.B .p0)
  cases h (.B .p1)
  cases h (.B .p2)
  cases h (.B .p3)
  rfl

def Inverts (u v : Pt → Pt) := (∀ x, v (u x)=x) ∧ (∀ y, u (v y)=y)

structure State where
  sites : Nine Pt
  full : ∃ v, Inverts sites.get v

def pos (s : State) := s.sites.get

def present (u v : Pt → Pt) (g : Inverts u v) : State :=
  ⟨fill u,v,fun x => (congrArg v (get_fill u x)).trans (g.1 x),
    fun y => (get_fill u (v y)).trans (g.2 y)⟩

def start := present id id ⟨fun _ => rfl,fun _ => rfl⟩

theorem State.equal {s t : State} (g : ∀ x, pos s x=pos t x) : s=t := by
  obtain ⟨u,_⟩ := s
  obtain ⟨v,_⟩ := t
  have eq : u=v := Nine.equal g
  cases eq
  rfl

theorem occurs (s : State) (x : Pt) : ∃ y, pos s y=x := by
  obtain ⟨v,_,right⟩ := s.full
  exact ⟨v x,right x⟩

abbrev Table := Nine (Nine Val)

def read (d : Table) (x y : Pt) := (d.get x).get y

def extract (s : State) : Table :=
  fill (fun x => fill (fun y => K (pos s x) (pos s y)))

theorem entry (s : State) (x y : Pt) : read (extract s) x y=K (pos s x) (pos s y) := by
  unfold read extract
  rw [get_fill,get_fill]

theorem table_equal (s t : State) :
    extract s=extract t ↔ ∀ x y, K (pos s x) (pos s y)=K (pos t x) (pos t y) := by
  constructor
  · intro eq x y
    rw [← entry,← entry,eq]
  · intro g
    exact Nine.equal (fun x => Nine.equal (fun y =>
      (entry s x y).trans ((g x y).trans (entry t x y).symm)))

def SamePresentation (s t : State) :=
  ∃ g, Symmetry K g ∧ ∀ x, g (pos s x)=pos t x

theorem complete : Complete extract SamePresentation := by
  intro s t
  apply (table_equal s t).trans
  constructor
  · intro test
    obtain ⟨v,left,right⟩ := s.full
    obtain ⟨w,l,r⟩ := t.full
    change ∀ x, v (pos s x)=x at left
    change ∀ y, pos s (v y)=y at right
    change ∀ x, w (pos t x)=x at l
    change ∀ y, pos t (w y)=y at r
    let g := fun y => pos t (v y)
    have send (x : Pt) : g (pos s x)=pos t x := congrArg (pos t) (left x)
    refine ⟨g,⟨?_,?_,fun y => ⟨pos s (w y),(send _).trans (r y)⟩⟩,send⟩
    · intro x y
      exact (test (v x) (v y)).symm.trans (by rw [right,right])
    · intro x y eq
      have same := (l (v x)).symm.trans ((congrArg w eq).trans (l (v y)))
      exact (right x).symm.trans ((congrArg (pos s) same).trans (right y))
  · rintro ⟨g,h,send⟩ x y
    rw [← send,← send,h.preserves]

theorem relational_completeness (P : State → V → Prop) :
    Invariant SamePresentation P ↔ Whole.Reads extract P :=
  complete.descent P

#print axioms table_equal
#print axioms complete
#print axioms relational_completeness
end Orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile
