import NativeFrameSolution

/-! One operation on previously realized finite inputs. It adds the
radial neighbour of the second input, with zero fixed. Each input
carries a finite label, but the operation need only return a point. -/
set_option genInjectivity false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w : X}

def Mate (Q : X → X → Prop) (e x y : X) :=
  Radial Q e x ∧ Radial Q e y ∧ ((Origin Q x ∧ Origin Q y) ∨ Q x y)

def Shift (Q : X → X → Prop) (e x y z : X) :=
  ∃ k, Mate Q e y k ∧ Projective.plus Q e x k z

structure Named (Q : X → X → Prop) (e f i : X) where
  point : X
  code : GaussianCode
  label : PointEncoded Q e f i code point

def ShiftData (Q : X → X → Prop) (e f i : X) :=
  ∃ B : Named Q e f i → Named Q e f i → X, ∀ a b, Shift Q e a.point b.point (B a b)

structure Machine (Q : X → X → Prop) (e i : X) (Y : Type) where
  point : Y → X
  B : Y → Y → Y
  zero : Y
  one : Y
  imag : Y
  origin : Origin Q (point zero)
  unit : point one = e
  direction : point imag = i
  valid : ∀ a b, Shift Q e (point a) (point b) (point (B a b))

theorem Machine.axis {Y : Type} (m : Machine Q e i Y) (a : Y) : Radial Q e (m.point a) := by
  obtain ⟨_,v,_⟩ := m.valid a a
  exact v.1

variable (h : Three Q e f i)
include h

theorem Named.axis (a : Named Q e f i) : Radial Q e a.point :=
  ((Form.at_code h).mpr a.label).axis

theorem Mate.reverse (m : Mate Q e x y) : Mate Q e y x :=
  ⟨m.2.1,m.1,m.2.2.imp (fun g => g.symm) (h.symmetric x y).mp⟩

theorem Mate.unique (m : Mate Q e x y) (k : Mate Q e x z) : y=z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  rcases m.2.2 with a|a <;> rcases k.2.2 with b|b
  · exact p.zero_unique a.2 b.2
  · exact False.elim (a.1 _ b)
  · exact False.elim (b.1 _ a)
  · exact p.radial_neighbor r (p.full_rays r t) m.1 m.2.1 k.2.1 a b

theorem Shift.unique (m : Shift Q e x y z) (k : Shift Q e x y w) : z=w := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,a,s⟩ := m
  obtain ⟨_,b,t⟩ := k
  obtain rfl := a.unique h b
  exact p.single ho ((projective_plus h _ _ _).mp s) ((projective_plus h _ _ _).mp t)

def mateCode (a : GaussianCode) :=
  cmul h (cmul h ⟨0,1,0⟩ ⟨0,1,0⟩) (cinv h (cstar h a))

theorem mate_label (a : Named Q e f i) :
    ∃ y, Mate Q e a.point y ∧ PointEncoded Q e f i (mateCode h a.code) y := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,neg,ii⟩ := h.square
  have minus := compute_mul h (CodeDraw.imag h) (CodeDraw.imag h) ii
  obtain ⟨u,star⟩ := p.conjugate_exists r (a.axis h)
  have named := compute_star h a.label star
  rcases p.origin_split r star.2.1 with zero|nz
  · have az : Origin Q a.point := by
      have eq := r.functional p.grid r.origin p.make (p.conj_involutive r t h.no_box star)
        (h.real_conj (h.real_zero zero))
      exact eq.symm ▸ zero
    have code : PointEncoded Q e f i (cinv h (cstar h a.code)) u :=
      (cinv_zero h named zero).symm ▸ CodeDraw.zero h zero
    exact ⟨u,⟨star.1,star.2.1,.inl ⟨az,zero⟩⟩,compute_mul h minus code
      (CodeDraw.times_zero h (product_axis ii) zero)⟩
  · obtain ⟨v,rv,_,inv,_⟩ := p.right_inverse r t star.2.1 nz
    obtain ⟨w,mv⟩ := p.product_exists r t (product_axis ii) rv
    obtain ⟨_,wu⟩ := p.product_exists r t (product_axis mv) star.2.1
    have eq := p.mul_assoc r t h.no_box mv (h.drawing_comm inv) wu
      (p.times_one r (product_axis ii))
    have hit := (star.2.2 w (product_axis mv)).mpr ⟨_,eq ▸ wu,neg⟩
    exact ⟨w,⟨star.1,product_axis mv,.inr ((h.symmetric _ _).mp hit)⟩,
      compute_mul h minus (compute_inv h named inv) mv⟩

theorem shift_label (a b : Named Q e f i) :
    ∃ z, Shift Q e a.point b.point z ∧
      PointEncoded Q e f i (cadd h a.code (mateCode h b.code)) z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,m,c⟩ := mate_label h b
  obtain ⟨_,s⟩ := p.sum_exists ho (a.axis h) m.2.1
  exact ⟨_,⟨_,m,(projective_plus h _ _ _).mpr s⟩,compute_add h a.label c s⟩

theorem shift_data (u : Uniform Q e f i) : ShiftData Q e f i := by
  obtain ⟨F,g⟩ := (uniform_iff_function (encode h)).mp u
  refine ⟨fun a b => F (cadd h a.code (mateCode h b.code)),?_⟩
  intro a b
  obtain ⟨_,step,c⟩ := shift_label h a b
  obtain rfl := h.code_unique c (g _)
  exact step

theorem machine (d : ShiftData Q e f i) : Nonempty (Machine Q e i (Named Q e f i)) := by
  obtain ⟨B,ok⟩ := d
  have label (a b : Named Q e f i) :
      PointEncoded Q e f i (cadd h a.code (mateCode h b.code)) (B a b) := by
    obtain ⟨_,step,c⟩ := shift_label h a b
    exact step.unique h (ok a b) ▸ c
  obtain ⟨z,hz⟩ := h.ground.2.reflection.origin
  exact ⟨Named.point,fun a b => ⟨B a b,_,label a b⟩,⟨z,_,CodeDraw.zero h hz⟩,
    ⟨e,_,CodeDraw.one h⟩,⟨i,_,CodeDraw.imag h⟩,hz,rfl,rfl,ok⟩

#print axioms Mate
#print axioms Shift
#print axioms Named
#print axioms ShiftData
#print axioms Machine
#print axioms Machine.axis
#print axioms Named.axis
#print axioms Mate.reverse
#print axioms Mate.unique
#print axioms Shift.unique
#print axioms mateCode
#print axioms mate_label
#print axioms shift_label
#print axioms shift_data
#print axioms machine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
