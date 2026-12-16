import RayModels

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionBalance
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)

/-- A represented norm. No choice of order or square root is needed. -/
def Cone (a : F) : Prop := ∃ b : F, b*b† = a

theorem cone_from_axis (a : F) : Cone a ↔ SquareValue Q pe pf (a,𝟘) :=
  (model_norm_iff a).symm

theorem cone_one : Cone (𝟙 : F) := ⟨𝟙,by rw [cj1,mul1]⟩

theorem cone_zero : Cone (𝟘 : F) := ⟨𝟘,zero_mul _⟩

theorem cone_diff (a : F) : Cone (a + -a) := (addN a).symm ▸ cone_zero

theorem cone_fixed (h : Cone a) : a†=a := by
  obtain ⟨b,rfl⟩ := h
  rw [cjM,cjJ,mulC]

theorem cone_join (ha : Cone a) (hb : Cone b) : Cone (a+b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact Fld.pyth x y

theorem cone_prod (ha : Cone a) (hb : Cone b) : Cone (a*b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x*y,by rw [cjM]; fring⟩

theorem cone_sq (ha : a†=a) : Cone (a*a) := ⟨a,by rw [ha]⟩

theorem cone_two : Cone (two : F) := cone_join cone_one cone_one

theorem cone_strict (ha : Cone a) (hb : Cone b) (na : a≠𝟘) : a+b≠𝟘 := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  intro vanish
  apply na
  rw [(Fld.aniso x y vanish).1,zero_mul]

theorem cone_inv (ha : Cone a) (inv : a*b=𝟙) : Cone b := by
  have k := cone_prod (cone_sq (self_conj_inv (cone_fixed ha) inv)) ha
  have eq : b*b*a = b := by rw [mulA,mulC b a,inv,mul1]
  exact eq ▸ k

theorem cone_divide (ha : Cone a) (na : a≠𝟘) (h : Cone (a*b)) : Cone b :=
  inv_cancel (mulI na) b ▸ cone_prod (cone_inv ha (mulI na)) h

theorem cone_chain (h : Cone (a + -b)) (k : Cone (b + -c)) : Cone (a + -c) := by
  rw [show a + -c = (a + -b) + (b + -c) by fring]
  exact cone_join h k

theorem cone_up (h : Cone (a + -b)) (k : Cone b) : Cone a := by
  have eq : a + -b + b = a := by fring
  exact eq ▸ cone_join h k

theorem cone_complement (ha : Cone a) (hb : Cone b) (k : a + b = 𝟘) : a=𝟘 := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  rw [(Fld.aniso x y k).1,zero_mul]

theorem cone_forces (ha : Cone a) (hb : Cone b) (na : a≠𝟘)
    (eq : a*a=b*b) : a=b := by
  apply mul_cancel (cone_strict ha hb na)
  calc
    _ = a*a + a*b := by fring
    _ = _ := by rw [eq]; fring

#print axioms Cone
#print axioms cone_from_axis
#print axioms cone_one
#print axioms cone_zero
#print axioms cone_diff
#print axioms cone_fixed
#print axioms cone_join
#print axioms cone_prod
#print axioms cone_sq
#print axioms cone_two
#print axioms cone_strict
#print axioms cone_inv
#print axioms cone_divide
#print axioms cone_chain
#print axioms cone_up
#print axioms cone_complement
#print axioms cone_forces
end Concise.FieldModel.SectionBalance
