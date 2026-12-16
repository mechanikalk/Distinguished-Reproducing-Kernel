import NativeIncidenceDiagram

/-! Equivariance on every generated content section for both signs.
The action on points admits an explicit preimage by the fourth iterate law. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
open NativeCompletedPointGeometry (Point)
open NativeJointSigned
variable {I : Type} {face : Bool}

theorem onto_action (s : Input face I) (y : Point) : ∃ x, action s x=y :=
  ⟨action s (action s (action s y)), action_four s y⟩

theorem carried (s : Input face I) (i : I) (x : Point) :
    content (successor s) i (action s x)=content s i x := by
  obtain ⟨rs,h⟩ : ∃ rs : List NRow, content s i=rows face rs := s.property.1 i
  rw [content_next s i rs h,h]
  clear h
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change r.1*canonical face (action s x) (action s r.2)+
      rows face (rs.map (move s)) (action s x) =
      r.1*canonical face x r.2+rows face rs x
    have hk : canonical face (action s x) (action s r.2)=canonical face x r.2 :=
      return_kernel face _ _ (direction_unit s) (phase_unit s) x r.2
    rw [hk,ih]

#print axioms onto_action
#print axioms carried
end Concise.NativeIncidenceDiagram
