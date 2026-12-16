import ReturnTriangleDataGram


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

open Concise.ClaudeModel Concise.ClaudeModel.Fld
variable {B₀ : Type} [Fld B₀]


theorem tg_omega_zero (s : Bool) (x y z : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘)
    (zero : tg_eta s x y * tg_eta s y z * tg_eta s z x = 𝟘) :
    tg_omega s x y z = 𝟘 := by
  have p := (tg_omega_norm s x y z a b c).trans zero
  have q : tg_omega s x y z * (tg_omega s x y z)† + (𝟘:B₀)*𝟘† = 𝟘 := by rw [zero_mul,add0,p]
  exact (Fld.aniso (tg_omega s x y z) 𝟘 q).1

theorem tg_zero_fibre (s : Bool) (x y z u v w : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘)
    (a' : tg_form s u u ≠ 𝟘) (b' : tg_form s v v ≠ 𝟘) (c' : tg_form s w w ≠ 𝟘)
    (xy : tg_eta s x y = tg_eta s u v) (yz : tg_eta s y z = tg_eta s v w)
    (zx : tg_eta s z x = tg_eta s w u)
    (zero : tg_eta s x y * tg_eta s y z * tg_eta s z x = 𝟘) :
    tg_det s x y z = tg_det s u v w := by
  apply (tg_gram_orbit_iff s x y z u v w a b c a' b' c' xy yz zx).mpr
  have h := tg_omega_zero s x y z a b c zero
  rw [xy,yz,zx] at zero
  exact .inl (h.trans (tg_omega_zero s u v w a' b' c' zero).symm)

theorem tg_half (x y z : Pt B₀)
    (xy : tg_eta true x y = 𝟘)
    (yz : tg_eta true y z = Fld.inv (two*two))
    (zx : tg_eta true z x = Fld.inv (two*two)) :
    tg_det true x y z = Fld.inv two := by
  have a := tg_model_compact_live x
  have b := tg_model_compact_live y
  have c := tg_model_compact_live z
  have h := tg_omega_zero true x y z a b c (by rw [xy,zero_mul,zero_mul])
  rw [tg_gram_identity true x y z a b c,h,xy,yz,zx]
  have d : (two:B₀) ≠ 𝟘 := two_ne
  apply Concise.ClaudeModel.mul_cancel (Concise.ClaudeModel.mul_ne d d)
  calc
    _ = (two:B₀)*two + -(two*two*Fld.inv (two*two)) + -(two*two*Fld.inv (two*two)) := by fring
    _ = (two:B₀)*(two*Fld.inv two) := by rw [mulI (Concise.ClaudeModel.mul_ne d d),mulI d]; fring [two]
    _ = _ := by fring

/-- A nonempty compact fibre with forced determinant one half.
    The lifted rows have determinant minus two, hence are independent. -/
theorem tg_zero_sample :
    let x : Pt B₀ := (𝟙,𝟘)
    let y : Pt B₀ := (-𝟙,𝟘)
    let z : Pt B₀ := (𝟘,𝟙)
    det (y.1 + -x.1,y.2 + -x.2) (z.1 + -x.1,z.2 + -x.2) ≠ 𝟘 ∧
    tg_eta true x y = 𝟘 ∧ tg_eta true y z = Fld.inv (two*two) ∧
    tg_eta true z x = Fld.inv (two*two) ∧ tg_omega true x y z = 𝟘 ∧
    tg_det true x y z = Fld.inv two := by
  intro x y z
  have xx : tg_form true x x = two := by dsimp only [x,tg_form,Concise.ClaudeModel.h]; fring [two]
  have yy : tg_form true y y = two := by dsimp only [y,tg_form,Concise.ClaudeModel.h]; fring [two]
  have zz : tg_form true z z = two := by dsimp only [z,tg_form,Concise.ClaudeModel.h]; fring [two]
  have p : tg_form true x y = 𝟘 := by dsimp only [x,y,tg_form,Concise.ClaudeModel.h]; fring [two]
  have q : tg_form true y z = 𝟙 := by dsimp only [y,z,tg_form,Concise.ClaudeModel.h]; fring [two]
  have r : tg_form true z x = 𝟙 := by dsimp only [z,x,tg_form,Concise.ClaudeModel.h]; fring [two]
  have a : tg_eta true x y = 𝟘 := by rw [tg_eta,p,zero_mul,zero_mul]
  have b : tg_eta true y z = Fld.inv (two*two) := by rw [tg_eta,q,yy,zz,cj1,mul1,one_mul]
  have c : tg_eta true z x = Fld.inv (two*two) := by rw [tg_eta,r,zz,xx,cj1,mul1,one_mul]
  refine ⟨?_,a,b,c,?_,tg_half x y z a b c⟩
  · intro h
    apply (two_ne (F:=B₀))
    calc
      _ = -det (y.1 + -x.1,y.2 + -x.2) (z.1 + -x.1,z.2 + -x.2) := by dsimp only [det,x,y,z]; fring [two]
      _ = _ := by rw [h,neg_zero]
  rw [tg_omega,p,zero_mul,zero_mul,zero_mul]

#print axioms tg_omega_zero
#print axioms tg_zero_fibre
#print axioms tg_half
#print axioms tg_zero_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
