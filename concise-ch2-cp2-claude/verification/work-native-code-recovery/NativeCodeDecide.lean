import NativeCodeDecidePair

/-! Equality and strict comparison use the same graph of the difference.
Only the two natural indices of its normal form are inspected at run time.
All geometric witnesses occur in the correctness proofs. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Numeral Plus)
variable {X : Type} {Q : X → X → Prop} {e f i x : X} {A : Nat × Nat}

theorem PairReading.zero (h : Three Q e f i) (g : PairReading Q e f A x) :
    Origin Q x ↔ A.1=A.2 := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,du,dv,sum⟩ := g
  have eq := Axis.numeral_iff (Axis.from_pressure (pressure_iff.mpr h)) du dv
  constructor
  · intro hx
    exact eq.mp (p.single ho sum (p.plus_zero (numeral_radial dv) hx))
  · intro tags
    exact p.cancel ho (p.plus_zero (numeral_radial dv) ho) (eq.mpr tags ▸ sum) ▸ ho

theorem PairReading.positive (h : Three Q e f i) (g : PairReading Q e f A x) :
    PositiveMark Q e f x ↔ A.2 < A.1 := by
  have zero := PairReading.zero h g
  obtain ⟨u,v,du,dv,sum⟩ := g
  constructor
  · intro marked
    have le := (nat_le_external h A.2 A.1).mp ⟨v,dv,u,du,.inr (by
      obtain ⟨n,dn⟩ := marked
      exact ⟨n,x,dn,sum⟩)⟩
    exact Nat.lt_of_le_of_ne le (fun eq => h.mark_nonzero marked (zero.mpr eq.symm))
  · intro lt
    have frame := Axis.from_pressure (pressure_iff.mpr h)
    obtain ⟨_,dy,_,dz,le⟩ := (nat_le_external h A.2 A.1).mpr (Nat.le_of_lt lt)
    obtain rfl := (Axis.numeral_iff frame dv dy).mpr rfl
    obtain rfl := (Axis.numeral_iff frame du dz).mpr rfl
    rcases le with eq|⟨n,w,dw,s⟩
    · exact False.elim (Nat.ne_of_lt lt ((Axis.numeral_iff frame dv du).mp eq))
    · obtain ⟨_,p,r,_,_⟩ := h.ground
      obtain ⟨_,ho⟩ := r.origin
      exact ⟨n,p.cancel ho s sum ▸ dw⟩

theorem equal_pair_iff (h : Three Q e f i) (s t : IntegerTerm) :
    IntegerTerm.Equal Q e f s t ↔
      (integer_pair (.sub t s)).1 = (integer_pair (.sub t s)).2 := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  constructor
  · rintro ⟨u,ds,dt⟩
    have rx := (int_match h h ds ds).radial h
    have d : IntegerTerm.Draw Q e f (.sub t s) o := ⟨u,dt,u,ds,p.plus_zero rx ho⟩
    exact (PairReading.zero h (PairReading.read h d)).mp ho
  · intro eq
    obtain ⟨x,d,_⟩ := int_exists h (.sub t s)
    have hx := (PairReading.zero h (PairReading.read h d)).mpr eq
    obtain ⟨_,dt,_,ds,sum⟩ := d
    have rx := ((p.vertical ho).mpr sum).axes.1
    exact ⟨_,ds,p.single ho sum (p.plus_zero rx hx) ▸ dt⟩

theorem less_pair_iff (h : Three Q e f i) (s t : IntegerTerm) :
    IntegerTerm.Less Q e f s t ↔
      (integer_pair (.sub t s)).2 < (integer_pair (.sub t s)).1 := by
  constructor
  · rintro ⟨u,ds,v,dt,n,x,dn,sum⟩
    have d : IntegerTerm.Draw Q e f (.sub t s) x := ⟨v,dt,u,ds,sum⟩
    exact (PairReading.positive h (PairReading.read h d)).mp ⟨n,dn⟩
  · intro lt
    obtain ⟨x,d,_⟩ := int_exists h (.sub t s)
    obtain ⟨n,dn⟩ := (PairReading.positive h (PairReading.read h d)).mpr lt
    obtain ⟨v,dt,u,ds,sum⟩ := d
    exact ⟨u,ds,v,dt,n,x,dn,sum⟩

def decide_equal (h : Three Q e f i) (s t : IntegerTerm) :
    Decidable (IntegerTerm.Equal Q e f s t) :=
  let p := integer_pair (.sub t s)
  match Nat.decEq p.1 p.2 with
  | .isTrue eq => .isTrue ((equal_pair_iff h s t).mpr eq)
  | .isFalse ne => .isFalse (fun g => ne ((equal_pair_iff h s t).mp g))

def decide_less (h : Three Q e f i) (s t : IntegerTerm) :
    Decidable (IntegerTerm.Less Q e f s t) :=
  let p := integer_pair (.sub t s)
  match Nat.decLt p.2 p.1 with
  | .isTrue lt => .isTrue ((less_pair_iff h s t).mpr lt)
  | .isFalse ge => .isFalse (fun g => ge ((less_pair_iff h s t).mp g))

#print axioms integer_pair
#print axioms PairReading.zero
#print axioms PairReading.positive
#print axioms equal_pair_iff
#print axioms less_pair_iff
#print axioms decide_equal
#print axioms decide_less
end Concise.NativeIncidenceDiagram.LocalBook.Profile
