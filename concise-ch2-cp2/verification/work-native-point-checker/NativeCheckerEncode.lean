import NativeCheckerLanguage

/-! Every finite question, program and proof has a simultaneous geometric
coding. The proof uses no total selection function from natural numbers
to points. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.PointCheck
open NativeIncidencePlane (Origin Radial Plus Numeral Both EitherBit)
open NativeClosureProof (Table Rule Question Proof)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z : X}

theorem encode {A B : Type} {R : A → B → Prop} (total : ∀ a, ∃ b, R a b) (xs : List A) :
    ∃ ys, Aligned R xs ys := by
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons a _ ih =>
    obtain ⟨b,g⟩ := total a
    obtain ⟨bs,k⟩ := ih
    exact ⟨b::bs,.cons g k⟩

variable (h : Three Q e f i)
include h

theorem number (n : Nat) : ∃ z, Numeral Q e f n z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨z,hz⟩ := r.origin
  refine Nat.rec (motive := fun k => ∃ z, Numeral Q e f k z) ⟨z,hz⟩ ?_ n
  intro _ ih
  obtain ⟨x,g⟩ := ih
  obtain ⟨y,inc⟩ := p.sum_exists hz (numeral_radial g) (.inl rfl)
  exact ⟨y,x,g,inc⟩

theorem code (xs : List Nat) : ∃ ys, Coded Q e f xs ys :=
  encode (number h) xs

theorem program (T : Table) : ∃ U, Encoded Q e f T U := by
  refine encode (fun r => ?_) T
  obtain ⟨us,ins⟩ := code h r.1
  obtain ⟨u,out⟩ := number h r.2
  exact ⟨(us,u),ins,out⟩

#print axioms encode
#print axioms number
#print axioms code
#print axioms program
end Concise.NativeIncidenceDiagram.LocalBook.PointCheck
