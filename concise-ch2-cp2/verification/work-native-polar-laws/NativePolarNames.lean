import NativePolarStability
import NativePolarCoordinatesTurns

/-! Three scoped replacements for uses of global axioms. Finite
families get actual witnesses. Radial rows can be compared as
predicates. A pair of radial labels represents a whole incidence row. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Grid Pairing AddPoint)
variable {X : Type} {Q : X → X → Prop} {e f i x y a b c d : X}

namespace LocalBook

def SameRow (Q : X → X → Prop) (x y : X) := ∀ z, Q x z ↔ Q y z

def PointNames (Q : X → X → Prop) (e f x : X) (v : X × X) := Grid Q e f v.1 v.2 x

/-- Simultaneous witnesses on any finite prefix. The same witness for
the sum is shared by both symmetry tests and the pairing test. -/
def FiniteReadings (Q : X → X → Prop) (e f : X) :=
  ∀ (x y : Nat → X) (n : Nat), ∃ a b c d : Nat → X, ∀ m, m < n →
    AddPoint Q e f (x m) (y m) (a m) ∧ Turn Q e f (a m) (b m) ∧
    Mirror Q e f (a m) (c m) ∧ Pairing Q e f (a m) (a m) (d m)

def RadialExtensionality (Q : X → X → Prop) (e : X) :=
  ∀ a b, Radial Q e a → Radial Q e b → SameRow Q a b →
    a=b ∧ Q a=Q b ∧ ∀ z, Q a z=Q b z

def RowRepresentation (Q : X → X → Prop) (e f : X) :=
  (∀ x, ∃ v, PointNames Q e f x v ∧ ∀ w, PointNames Q e f x w → w=v) ∧
  ∀ x y v w, PointNames Q e f x v → PointNames Q e f y w → (SameRow Q x y ↔ v=w)

/-- Recursion on the requested length keeps the existential inside
Prop. The default at index zero is never used for an out-of-range proof. -/
theorem finite_witnesses {Y : Type} (P : Nat → Y → Prop) (total : ∀ m, ∃ y, P m y)
    (n : Nat) : ∃ v : Nat → Y, ∀ m, m < n → P m (v m) := by
  refine Nat.rec (motive := fun k => ∃ v : Nat → Y, ∀ m, m < k → P m (v m)) ?_ ?_ n
  · obtain ⟨y,_⟩ := total 0
    exact ⟨fun _ => y,fun m h => False.elim (Nat.not_lt_zero m h)⟩
  · rintro k ⟨v,hv⟩
    obtain ⟨z,hz⟩ := total k
    refine ⟨fun j => if j=k then z else v j,fun m hm => ?_⟩
    change P m (if m=k then z else v m)
    split
    · rename_i he
      exact he.symm ▸ hz
    · rename_i ne
      exact hv m ((Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm)).resolve_left ne)

#print axioms finite_witnesses
end LocalBook

namespace PencilMoves
open LocalBook (SameRow PointNames FiniteReadings RadialExtensionality RowRepresentation)
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
variable (hb : ¬ Box Q)
include p r

theorem radial_extensionality : RadialExtensionality Q e := by
  intro u v hu hv eq
  obtain ⟨_,ho⟩ := r.origin
  obtain rfl := p.grid.strip_eq (fun z _ => eq z) hu ho (p.on_axis hv ho)
  exact ⟨rfl,rfl,fun _ => rfl⟩

include pr

theorem finite_readings : FiniteReadings Q e f := by
  intro u v n
  let P (m : Nat) (w : X × X × X × X) :=
    AddPoint Q e f (u m) (v m) w.1 ∧ Turn Q e f w.1 w.2.1 ∧
      Mirror Q e f w.1 w.2.2.1 ∧ Pairing Q e f w.1 w.1 w.2.2.2
  have all (m : Nat) : ∃ w, P m w := by
    obtain ⟨s,hs⟩ := p.point_add r (u m) (v m)
    obtain ⟨j,hj⟩ := p.turn_exists r s
    obtain ⟨k,hk⟩ := p.mirror_exists r s
    obtain ⟨t,ht⟩ := p.pairing_exists r pr s s
    exact ⟨(s,j,k,t),hs,hj,hk,ht⟩
  obtain ⟨w,hw⟩ := LocalBook.finite_witnesses P all n
  exact ⟨fun m => (w m).1,fun m => (w m).2.1,fun m => (w m).2.2.1,fun m => (w m).2.2.2,hw⟩

include hb

theorem row_labels (hx : Grid Q e f a b x) (hy : Grid Q e f c d y) :
    SameRow Q x y ↔ a=c ∧ b=d := by
  constructor
  · intro eq
    obtain ⟨o,ho⟩ := r.origin
    constructor
    · exact p.grid.strip_eq (fun t ht => (hy.2.2.1 t ht).trans
        ((eq t).symm.trans (hx.2.2.1 t ht).symm)) hy.1 ho (p.on_axis hx.1 ho)
    · apply p.grid.strip_eq _ hy.2.1 ho (p.on_axis hx.2.1 ho)
      obtain ⟨_,hu⟩ := p.make b a hx.2.1 hx.1
      obtain ⟨_,hv⟩ := p.make d c hy.2.1 hy.1
      intro t ht
      obtain ⟨v,hz⟩ := p.make o t (zero_axis ho) ht
      exact (p.grid.vertical_probe hy hv ho (p.on_axis ht ho) hz).trans
        ((eq v).symm.trans (p.grid.vertical_probe hx hu ho (p.on_axis ht ho) hz).symm)
  · rintro ⟨rfl,rfl⟩ z
    obtain ⟨t,h⟩ := p.pairing_exists r pr x z
    obtain ⟨_,_,_,_,_,_,_,_,g,k,u,v,j,m,s⟩ := h
    obtain ⟨rfl,rfl⟩ := p.point_labels r hx g
    have l : Pairing Q e f x z t := ⟨_,_,_,_,_,_,_,_,hx,k,u,v,j,m,s⟩
    have w : Pairing Q e f y z t := ⟨_,_,_,_,_,_,_,_,hy,k,u,v,j,m,s⟩
    exact (p.edge_pairing r pr hb l).trans (p.edge_pairing r pr hb w).symm

theorem row_representation : RowRepresentation Q e f := by
  constructor
  · intro u
    obtain ⟨j,k,h⟩ := p.grid.cover u
    refine ⟨(j,k),h,?_⟩
    rintro ⟨b',c'⟩ g
    obtain ⟨rfl,rfl⟩ := p.point_labels r h (show Grid Q e f b' c' u from g)
    rfl
  · rintro u v ⟨b',c'⟩ ⟨j,k⟩ hx hy
    apply (p.row_labels r pr hb (show Grid Q e f b' c' u from hx)
      (show Grid Q e f j k v from hy)).trans
    exact ⟨fun ⟨h,g⟩ => h ▸ g ▸ rfl,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

#print axioms radial_extensionality
#print axioms finite_readings
#print axioms row_labels
#print axioms row_representation
end PencilMoves
end Concise.NativeIncidenceDiagram
