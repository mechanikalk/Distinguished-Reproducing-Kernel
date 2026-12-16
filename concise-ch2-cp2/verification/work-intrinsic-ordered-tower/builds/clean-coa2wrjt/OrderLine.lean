import OrderUnion
import OrderFloor

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Euclid
open ClaudeModel ClaudeModel.Fld

def Line := Ordered.series.Limit
instance lineField : Fld Line := Ordered.series.model

theorem stable (x : Line) : x†=x := rfl

abbrev Complex := Cplx Line
instance complexField : Fld Complex := Cplx.field stable

def enumerator : Listing Line :=
  ⟨Ordered.series.key,Ordered.series.put,Ordered.series.put_key⟩

def complexListing : Listing Complex where
  encode p := (enumerator.prod enumerator).encode (p.re,p.im)
  decode n := let p := (enumerator.prod enumerator).decode n
              ⟨p.1,p.2⟩
  back p := congrArg (fun q : Line × Line => (Cplx.mk q.1 q.2 : Complex))
    ((enumerator.prod enumerator).back (p.re,p.im))

theorem square_iff (x : Line) : Ordered.nonneg x ↔ Mesh.Square x := Ordered.root_iff x

def signTest (x : Line) : Decidable (Mesh.Square x) :=
  match Ordered.decNonneg x with
  | .isTrue p => .isTrue ((square_iff x).mp p)
  | .isFalse q => .isFalse (fun s => q ((square_iff x).mpr s))

theorem total (x : Line) : Mesh.Square x ∨ Mesh.Square (-x) :=
  (Ordered.both_signs x).imp (square_iff _).mp (square_iff _).mp

abbrev num := Mesh.count Line

theorem bounded (x : Line) : ∃ n, Mesh.Square (num n + -x) := by
  obtain ⟨n,h⟩ := Ordered.bounded_above x
  exact ⟨n,(square_iff _).mp h⟩

/- The earlier field admitted a square root of two but no fourth root.
   In this field both exist, with a coherent choice of the sign. -/
theorem fourth : ∃ y : Line, y*y*(y*y) = 𝟙+𝟙 := by
  obtain ⟨x,h⟩ := Mesh.sq_add stable Mesh.sq_one Mesh.sq_one
  rcases total x with ⟨y,e⟩|⟨y,e⟩
  · exact ⟨y,by rw [e,h]⟩
  exact ⟨y,by rw [e,neg_mul,mul_neg,neg_neg,h]⟩

theorem phase : ∃ i : Complex, i*i = -𝟙 ∧ i† = -i ∧ i† ≠ i :=
  ⟨Cplx.i Line,Cplx.i_sq stable,Cplx.i_conj stable,Cplx.i_conj_ne stable⟩

#print axioms lineField
#print axioms complexField
#print axioms signTest
#print axioms phase
#print axioms fourth
end Concise.FieldModel.Euclid
