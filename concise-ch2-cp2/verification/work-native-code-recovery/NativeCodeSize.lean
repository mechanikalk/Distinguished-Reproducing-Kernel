import NativeCodeEvolution

/-! A geometry realizing the recovery conditions cannot have finitely
many different incidence rows. The argument needs only one finite
assignment at a time, with no countable choice. -/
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

private theorem capacity (n : Nat) (P : Nat → Nat → Prop)
    (total : ∀ j, ∃ k, k<n ∧ P j k)
    (one : ∀ {u v k}, P u k → P v k → u=v) : False := by
  induction n generalizing P with
  | zero =>
    obtain ⟨_,lt,_⟩ := total 0
    exact Nat.not_lt_zero _ lt
  | succ n ih =>
    obtain ⟨a,ag,ha⟩ := total 0
    let shift := fun k => if k=a then n else k
    refine ih (fun j k => P j.succ (shift k)) ?_ ?_
    · intro j
      obtain ⟨k,lt,g⟩ := total j.succ
      have ne : k≠a := fun eq => Nat.noConfusion (one (eq ▸ g) ha)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with sm|eq
      · exact ⟨k,sm,show P _ (if k=a then n else k) from (if_neg ne).symm ▸ g⟩
      · have an : a<n := by
          have diff : n≠a := eq ▸ ne
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ag) (fun h => diff h.symm)
        refine ⟨a,an,?_⟩
        change P j.succ (if a=a then n else a)
        rw [if_pos rfl,← eq]
        exact g
    · exact fun g l => Nat.succ.inj (one g l)

theorem no_finite_rows (h : Three Q e f i) (n : Nat) (items : Nat → X)
    (all : ∀ x, ∃ k, k<n ∧ SameRow Q x (items k)) : False := by
  let frame := Axis.from_pressure (pressure_iff.mpr h)
  refine capacity n (fun j k => ∃ x, Numeral Q e f j x ∧ SameRow Q x (items k)) ?_ ?_
  · intro j
    obtain ⟨x,key⟩ := Axis.number frame j
    obtain ⟨k,lt,hx⟩ := all x
    exact ⟨k,lt,x,key,hx⟩
  · rintro u v k ⟨x,hx,sx⟩ ⟨y,hy,sy⟩
    obtain ⟨_,m,r,t,_⟩ := h.ground
    obtain ⟨_,ho⟩ := r.origin
    have eq : SameRow Q x y := fun z => (sx z).trans (sy z).symm
    exact (Axis.numeral_iff frame hx hy).mp
      (((m.row_labels r t h.no_box (m.on_axis (numeral_radial hx) ho)
        (m.on_axis (numeral_radial hy) ho)).mp eq).1)

namespace Orbit
def points : Nat → Pt
  | 0 => .origin
  | 1 => .A .p0
  | 2 => .A .p1
  | 3 => .A .p2
  | 4 => .A .p3
  | 5 => .B .p0
  | 6 => .B .p1
  | 7 => .B .p2
  | _ => .B .p3

theorem nine (x : Pt) : ∃ k, k<9 ∧ x=points k := by
  cases x with
  | origin => exact ⟨0,by decide,rfl⟩
  | A t =>
    cases t
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
    · exact ⟨4,by decide,rfl⟩
  | B t =>
    cases t
    · exact ⟨5,by decide,rfl⟩
    · exact ⟨6,by decide,rfl⟩
    · exact ⟨7,by decide,rfl⟩
    · exact ⟨8,by decide,rfl⟩

theorem no_relation (R : Pt → Pt → Prop) (e f i : Pt) : ¬ Three R e f i := by
  intro h
  apply no_finite_rows h 9 points
  intro x
  obtain ⟨k,lt,rfl⟩ := nine x
  exact ⟨k,lt,fun _ => Iff.rfl⟩

theorem no_state_book (s : State) (e f i : Pt) :
    ¬ Axis.ConditionalBook (fun x y => read (extract s) x y=zeroVal) e f i :=
  fun g => no_relation _ _ _ _ (pressure_iff.mp (Axis.conditional_iff.mp g))

#print axioms no_finite_rows
#print axioms no_relation
#print axioms no_state_book
end Orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile
