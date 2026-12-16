import NativeCodePeriod

/-! The order test can be made on the entire state. The witness to
nontriviality of the square need not be a specified mark. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y}

variable {S T : X → X → Prop} {j m d r t : X}

def Twice (S : X → X → Prop) (x y : X) := ∃ u, S x u ∧ S u y

def PeriodFour (Q : X → X → Prop) (S : X → X → Prop) :=
  (∀ x y z u v, S x y → S y z → S z u → S u v → SameRow Q v x) ∧
  ∃ x y z, S x y ∧ S y z ∧ ¬ SameRow Q z x

theorem Central.twice (g : Central Q e f S) : Central Q e f (Twice S) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨y,a⟩ := g.1.total x
    obtain ⟨_,b⟩ := g.1.total y
    exact ⟨_,_,a,b⟩
  · intro y
    obtain ⟨z,b⟩ := g.1.onto y
    obtain ⟨_,a⟩ := g.1.onto z
    exact ⟨_,_,a,b⟩
  · rintro x y u v left right ⟨w,a,b⟩
    exact ⟨w,g.1.respects left (fun _ => Iff.rfl) a,g.1.respects (fun _ => Iff.rfl) right b⟩
  · rintro x y u v ⟨_,a,b⟩ ⟨_,c,d⟩ z
    exact (g.1.pairing a c z).trans (g.1.pairing b d z)
  · intro T d x y u v sx sy
    constructor
    · rintro ⟨z,a,b⟩
      obtain ⟨w,zw⟩ := d.total z
      exact ⟨w,(g.2 T d sx zw).mp a,(g.2 T d zw sy).mp b⟩
    · rintro ⟨w,a,b⟩
      obtain ⟨z,zw⟩ := d.onto w
      exact ⟨z,(g.2 T d sx zw).mpr a,(g.2 T d zw sy).mpr b⟩

variable (h : Three Q e f i)
include h

theorem Central.rigid (g : Central Q e f S) (mark : S e e) (move : S x y) :
    SameRow Q y x := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have turn : Turn Q e f f e :=
    ⟨_,_,_,p.mark_from_projection t (p.unit_from_reflection r) ho,
      ⟨_,ho,p.plus_zero (zero_axis ho) ho⟩,p.on_axis (.inl rfl) ho⟩
  have fixed : S f f := (g.2 _ (turn_action h) turn turn).mpr mark
  obtain ⟨a,b,gx⟩ := p.grid.cover x
  obtain ⟨_,_,gy⟩ := p.grid.cover y
  exact (p.row_labels r t h.no_box gy gx).mpr
    ⟨p.pairing_unique r t (pair_first h gy) ((g.1.pairing move mark a).mp (pair_first h gx)),
     p.pairing_unique r t (pair_second h gy) ((g.1.pairing move fixed b).mp (pair_second h gx))⟩

theorem Central.period_at (g : Central Q e f S) (period : PeriodFour Q S) :
    FourAt Q e S := by
  obtain ⟨x,sx⟩ := g.1.total e
  obtain ⟨y,sy⟩ := g.1.total x
  obtain ⟨z,sz⟩ := g.1.total y
  obtain ⟨w,sw⟩ := g.1.total z
  refine ⟨x,y,z,w,sx,sy,sz,sw,period.1 _ _ _ _ _ sx sy sz sw,?_⟩
  intro back
  obtain ⟨_,_,_,a,b,ne⟩ := period.2
  have fixed : Twice S e e := g.twice.1.respects (fun _ => Iff.rfl) back ⟨x,sx,sy⟩
  exact ne (g.twice.rigid h fixed ⟨_,a,b⟩)

theorem Central.oriented (g : Central Q e f S) (period : PeriodFour Q S) :
    ∃ j, S e j ∧ Three Q e f j := by
  obtain ⟨_,_,a,b,c⟩ := g.contact h (g.period_at h period)
  exact ⟨_,a,g.mark h a b c⟩

#print axioms Central.twice
#print axioms Central.rigid
#print axioms Central.period_at
#print axioms Central.oriented
end Concise.NativeIncidenceDiagram.LocalBook.Profile
