import NativeRadial
import NativeFrameTransport

/-! Grid construction with a binary relation and two marked points.
No coordinate, linear operation or scalar is an input to these predicates. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidencePlane
open NativeSelection NativeCompletedScalarAlgebra NativeRelationSelection
variable {X : Type}

def Same (P : X → X → Prop) (e x y : X) : Prop :=
  ∀ w, Radial P e w → (P x w ↔ P y w)

def Corner (P : X → X → Prop) (e f d : X) : Prop :=
  Same P e e d ∧ Same P f f d

def Grid (P : X → X → Prop) (e f a b z : X) : Prop :=
  Radial P e a ∧ Radial P e b ∧ Same P e a z ∧
    ∃ d w, Corner P e f d ∧ Radial P d w ∧ Same P e b w ∧ Same P f z w

/-- Used only to verify the interpretation of the relational formulas. -/
structure ChartMap (P : X → X → Prop) where
  atPoint : Vec 2 → X
  onto : ∀ x, ∃ a b, atPoint (vec a b)=x
  inj : ∀ {x y}, atPoint x=atPoint y → x=y
  incidence : ∀ x y, P (atPoint x) (atPoint y) ↔ orthogonal x y

namespace ChartMap
variable {P : X → X → Prop} (C : ChartMap P)

def xy (a b : Scalar) := C.atPoint (vec a b)
def axisPoint (a : Scalar) := C.xy a 0
def E := C.xy 1 0
def F := C.xy 0 1
def D := C.xy 1 1

theorem exists_xy (x : X) : ∃ a b, C.xy a b=x := C.onto x

theorem xy_iff (a b c d : Scalar) : C.xy a b=C.xy c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    have he : vec a b=vec c d := C.inj h
    exact ⟨congrFun he 0,congrFun he 1⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem incident (a b c d : Scalar) :
    P (C.xy a b) (C.xy c d) ↔ 1+(a*star c+b*star d)=0 := by
  rw [xy,xy,C.incidence,orthogonal,overlap_two]
  rfl

theorem radial (a b c d : Scalar) :
    Radial P (C.xy a b) (C.xy c d) ↔ a*d=b*c := by
  have h : (∃ w, P (C.xy a b) w ∧ P (C.xy c d) w) ↔
      ∃ w, orthogonal (vec a b) w ∧ orthogonal (vec c d) w := by
    constructor
    · rintro ⟨w,h₁,h₂⟩
      obtain ⟨p,q,rfl⟩ := C.exists_xy w
      exact ⟨vec p q,(C.incidence _ _).mp h₁,(C.incidence _ _).mp h₂⟩
    · rintro ⟨w,h₁,h₂⟩
      exact ⟨C.atPoint w,(C.incidence _ _).mpr h₁,(C.incidence _ _).mpr h₂⟩
  have hi : C.xy a b=C.xy c d ↔ vec a b=vec c d := ⟨C.inj,congrArg C.atPoint⟩
  unfold Radial
  rw [h,hi]
  exact radial_iff (vec a b) (vec c d)

theorem origin (x : X) : Origin P x ↔ x=C.axisPoint 0 := by
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  constructor
  · intro h
    exact congrArg C.atPoint ((origin_iff (vec a b)).mp (fun y hy =>
      h _ ((C.incidence _ _).mpr hy)))
  · intro he
    rw [he]
    intro y hy
    obtain ⟨c,d,rfl⟩ := C.exists_xy y
    exact (origin_iff (vec 0 0)).mpr rfl _ ((C.incidence _ _).mp hy)

theorem axis (x : X) : Radial P C.E x ↔ ∃ a, x=C.axisPoint a := by
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  rw [E,C.radial]
  constructor
  · intro h
    exact ⟨a,(C.xy_iff _ _ _ _).mpr ⟨rfl,by grind only⟩⟩
  · rintro ⟨t,h⟩
    have hb := ((C.xy_iff _ _ _ _).mp h).2
    grind only

theorem diagonal (x : X) : Radial P C.D x ↔ ∃ a, x=C.xy a a := by
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  rw [D,C.radial]
  constructor
  · intro h
    exact ⟨a,(C.xy_iff _ _ _ _).mpr ⟨rfl,by grind only⟩⟩
  · rintro ⟨t,h⟩
    obtain ⟨rfl,rfl⟩ := (C.xy_iff _ _ _ _).mp h
    grind only

theorem same (a b c d e f : Scalar) (hn : star e≠0 ∨ star f≠0) :
    Same P (C.xy e f) (C.xy a b) (C.xy c d) ↔ a*star e+b*star f=c*star e+d*star f := by
  constructor
  · intro h
    apply affine_zeros_determine
    intro t
    have hr := h (C.xy (star t*e) (star t*f)) ((C.radial _ _ _ _).mpr (by grind only))
    rw [C.incident,C.incident,star_mul,star_mul,star_involutive] at hr
    rw [show t*(a*star e+b*star f)=a*(t*star e)+b*(t*star f) by grind only,
      show t*(c*star e+d*star f)=c*(t*star e)+d*(t*star f) by grind only]
    exact hr
  · intro h w hw
    obtain ⟨p,q,rfl⟩ := C.exists_xy w
    rw [C.radial] at hw
    have hs := congrArg star hw
    rw [star_mul,star_mul] at hs
    rw [C.incident,C.incident]
    by_cases he : star e=0
    · have hf := hn.resolve_left (fun h => h he)
      have hp := ((mul_eq_zero_iff (star f) (star p)).mp (by grind only)).resolve_left hf
      have hb := ((mul_eq_zero_iff (star f) (b-d)).mp (by grind only)).resolve_left hf
      grind only
    · have hr := ((mul_eq_zero_iff (star e)
        (a*star p+b*star q-(c*star p+d*star q))).mp (by grind only)).resolve_left he
      grind only

end ChartMap
end Concise.NativeIncidencePlane
