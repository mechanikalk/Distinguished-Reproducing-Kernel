import ModReturnPair

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Concise.NativeIncidenceDiagram
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Numeral Plus Times Difference Opposite Conjugate)
open _root_.Concise.NativeIncidenceDiagram.PencilMoves (zero_axis product_axis)
open Seed Flow
variable {X : Type} {Q : X → X → Prop} {e f i : X}

/- Finite integer comparison needs the drawings of Basic alone.
   Adapt the integer pair argument from NativeCodeDecide. -/
variable {x : X} {A : Nat × Nat}

theorem int_draw (h : Basis.Basic Q e f i) (u : IntegerTerm) :
    ∃ x, IntegerTerm.Draw Q e f u x ∧ Radial Q e x := by
  obtain ⟨_,m,s,t,_⟩ := h.ground
  obtain ⟨o,ho⟩ := s.origin
  have nat := Axis.number h.frame
  have opp {x : X} (hx : Radial Q e x) : ∃ y, Opposite Q e f x y ∧ Radial Q e y := by
    obtain ⟨_,add⟩ := m.solve ho hx (zero_axis ho)
    exact ⟨_,⟨o,ho,add⟩,((m.vertical ho).mpr add).axes.2.1⟩
  induction u with
  | nat n =>
    obtain ⟨_,hx⟩ := nat n
    exact ⟨_,hx,numeral_radial hx⟩
  | lit j =>
    obtain ⟨_,d⟩ := h.literal j
    exact ⟨_,d,h.signed_axis ⟨_,d⟩⟩
  | one => exact ⟨e,rfl,.inl rfl⟩
  | neg _ ih =>
    obtain ⟨_,hx,rx⟩ := ih
    obtain ⟨_,neg,hr⟩ := opp rx
    exact ⟨_,⟨_,hx,neg⟩,hr⟩
  | add _ _ ih jh =>
    obtain ⟨_,hx,rx⟩ := ih
    obtain ⟨_,hy,ry⟩ := jh
    obtain ⟨_,add⟩ := m.sum_exists ho rx ry
    exact ⟨_,⟨_,hx,_,hy,add⟩,add.1⟩
  | mul _ _ ih jh =>
    obtain ⟨_,hx,rx⟩ := ih
    obtain ⟨_,hy,ry⟩ := jh
    obtain ⟨_,mul⟩ := m.product_exists s t rx ry
    exact ⟨_,⟨_,hx,_,hy,mul⟩,product_axis mul⟩
  | sub _ _ ih jh =>
    obtain ⟨_,hx,rx⟩ := ih
    obtain ⟨_,hy,ry⟩ := jh
    obtain ⟨_,add⟩ := m.solve ho ry rx
    exact ⟨_,⟨_,hx,_,hy,add⟩,((m.vertical ho).mpr add).axes.2.1⟩

theorem zero_pair (h : Basis.Basic Q e f i) (g : PairReading Q e f A x) :
    Origin Q x ↔ A.1=A.2 := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,du,dv,sum⟩ := g
  have eq := Axis.numeral_iff h.frame du dv
  constructor
  · intro hx
    exact eq.mp (p.single ho sum (p.plus_zero (numeral_radial dv) hx))
  · intro tags
    exact p.cancel ho (p.plus_zero (numeral_radial dv) ho) (eq.mpr tags ▸ sum) ▸ ho

theorem positive_pair (h : Basis.Basic Q e f i) (g : PairReading Q e f A x) :
    PositiveMark Q e f x ↔ A.2 < A.1 := by
  have zero := zero_pair h g
  obtain ⟨u,v,du,dv,sum⟩ := g
  constructor
  · intro marked
    have le := (Basis.order_iff h A.2 A.1).mp ⟨v,dv,u,du,.inr (by
      obtain ⟨n,dn⟩ := marked
      exact ⟨n,x,dn,sum⟩)⟩
    exact Nat.lt_of_le_of_ne le (fun eq => h.mark_nonzero marked (zero.mpr eq.symm))
  · intro lt
    have frame := h.frame
    obtain ⟨_,dy,_,dz,le⟩ := (Basis.order_iff h A.2 A.1).mpr (Nat.le_of_lt lt)
    obtain rfl := (Axis.numeral_iff frame dv dy).mpr rfl
    obtain rfl := (Axis.numeral_iff frame du dz).mpr rfl
    rcases le with eq|⟨n,w,dw,s⟩
    · exact False.elim (Nat.ne_of_lt lt ((Axis.numeral_iff frame dv du).mp eq))
    · obtain ⟨_,p,r,_,_⟩ := h.ground
      obtain ⟨_,ho⟩ := r.origin
      exact ⟨n,p.cancel ho s sum ▸ dw⟩

theorem basic_less (h : Basis.Basic Q e f i) (s t : IntegerTerm) :
    IntegerTerm.Less Q e f s t ↔
      (integer_pair (.sub t s)).2 < (integer_pair (.sub t s)).1 := by
  constructor
  · rintro ⟨u,ds,v,dt,n,x,dn,sum⟩
    have d : IntegerTerm.Draw Q e f (.sub t s) x := ⟨v,dt,u,ds,sum⟩
    exact (positive_pair h (h.read d)).mp ⟨n,dn⟩
  · intro lt
    obtain ⟨x,d,_⟩ := int_draw h (.sub t s)
    obtain ⟨n,dn⟩ := (positive_pair h (h.read d)).mpr lt
    obtain ⟨v,dt,u,ds,sum⟩ := d
    exact ⟨u,ds,v,dt,n,x,dn,sum⟩

#print axioms int_draw
#print axioms zero_pair
#print axioms positive_pair
#print axioms basic_less
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
