import NativeSeedPositiveOrbit
import NativeSeedPower

/-! Restricting the unit-column test to marked diagonals recovers
integer norm witnesses. This smaller test already forces anisotropy
of the two-coordinate pairing. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Conjugate Pairing Numeral)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c o u v : X}

open NativeIncidencePlane (Same)
variable {K : X → X → X → Prop}

def MarkedColumn (Q : X → X → Prop) (e : X) :=
  ∀ x a, Same Q e e x → Projective.Mark Q e a → ProjectivePairing Q e x x a →
    ∃ y, Radial Q e y ∧ ProjectivePairing Q e y y a

def MarkedOrbits (K : X → X → X → Prop) :=
  ∃ o e, ConstantRow K o e ∧
    ∀ x a, Same (KernelEdges K) e e x → Projective.Mark (KernelEdges K) e a →
      ProjectivePairing (KernelEdges K) e x x a →
      ∃ y S, Radial (KernelEdges K) e y ∧ TableAction K S ∧ S x y

variable (h : Three Q e f i)
include h

theorem marked_value (col : MarkedColumn Q e) (a : X) (m : Projective.Mark Q e a) :
    Represented Q e f a := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  apply m.induction (Represented Q e f) (fun o hz => ⟨o,zero_norm h hz⟩)
  intro x y mx rep s
  obtain ⟨z,first,pair⟩ := step_column h rep (p.commute ho ((projective_plus h _ _ _).mp s))
  exact (represented_iff h y).mpr (col z y first (mx.step s) pair)

theorem numeral_mark {n : Nat} (num : Numeral Q e f n a) : Projective.Mark Q e a := by
  refine Nat.rec (motive := fun k => ∀ {b}, Numeral Q e f k b → Projective.Mark Q e b)
    (fun {_} ho => Projective.Mark.zero ho) ?_ n num
  rintro _ ih _ ⟨_,key,step⟩
  exact (ih key).step ((projective_plus h _ _ _).mpr step)

theorem marked_column_iff : MarkedColumn Q e ↔ MarkNorms Q e f := by
  refine ⟨fun col a ⟨_,num⟩ => marked_value h col a (numeral_mark h num),?_⟩
  intro marks x a _ ma _
  apply (represented_iff h a).mp
  have kind : Origin Q a ∨ PositiveMark Q e f a := by
    have num : ∃ n, Numeral Q e f n a := by
      apply ma (fun y => ∃ n, Numeral Q e f n y) (fun _ ho => ⟨0,ho⟩)
      rintro _ _ ⟨n,key⟩ s
      exact ⟨n.succ,_,key,(projective_plus h _ _ _).mp s⟩
    obtain ⟨n,hn⟩ := num
    cases n with
    | zero => exact .inl hn
    | succ k => exact .inr ⟨k,hn⟩
  exact kind.elim (fun ho => ⟨a,zero_norm h ho⟩) (marks a)

omit h in
theorem restrict_orbits (all : ColumnOrbits K) : MarkedOrbits K := by
  obtain ⟨o,e,k,test⟩ := all
  exact ⟨o,e,k,fun x _ col _ _ => test x col⟩

omit h in
theorem marked_orbit_column (g : RealizesKernel Q e f i K) (orbits : MarkedOrbits K) :
    MarkedColumn (KernelEdges K) e := by
  obtain ⟨o,a,row,target⟩ := orbits
  obtain ⟨_,eq⟩ := (g.constant o a).mp row
  subst a
  intro x t col mt pair
  obtain ⟨y,S,ry,act,xy⟩ := target x t col mt pair
  have d := decoded_kernel g
  have q := ((d.actions S).mp act).pairing xy xy t
  exact ⟨y,ry,(projective_pairing d.1 _ _ _).mpr (q.mp ((projective_pairing d.1 _ _ _).mp pair))⟩

omit h in
theorem orbit_marks (g : RealizesKernel Q e f i K) (orbits : MarkedOrbits K) :
    MarkNorms Q e f := by
  have d := decoded_kernel g
  have marks := (marked_column_iff d.1).mp (marked_orbit_column g orbits)
  let j : Relabel Q (KernelEdges K) := ⟨id,fun h => h,fun x => ⟨x,rfl⟩,g.direct_edges⟩
  rintro a ⟨n,num⟩
  obtain ⟨x,_,c,m⟩ := marks a ⟨n,(j.numeral e f n.succ a).mp num⟩
  exact ⟨x,_,(j.conjugate e f _ _).mpr c,(j.times e f _ _ _).mpr m⟩

omit h in
theorem marked_orbit_definite (g : RealizesKernel Q e f i K) (orbits : MarkedOrbits K)
    (p : Pairing Q e f x x a) : Origin Q a ↔ Origin Q x :=
  scalar_definite g.1 (orbit_marks g orbits) p

#print axioms MarkedColumn
#print axioms MarkedOrbits
#print axioms marked_value
#print axioms marked_column_iff
#print axioms restrict_orbits
#print axioms marked_orbit_column
#print axioms orbit_marks
#print axioms marked_orbit_definite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
