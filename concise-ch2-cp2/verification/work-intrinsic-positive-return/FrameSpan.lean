import FramePlane

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
variable {F X : Type} [Fld F] {G : X → X → F} {q : X → X} {u v x y : X} {a b c t : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {K : X → X → X → Prop} {e f o : X}

/-- Closure under two-term combinations of comparison rows.
    This specifies no operations on points and no cardinality. -/
def RowSpan (G : X → X → F) :=
  ∀ (x y : X) (a b : F), ∃ w, ∀ z, G w z=a*G x z+b*G y z

theorem row_multiples (span : RowSpan G) (x : X) (t : F) :
    ∃ w, ∀ z, G w z=t*G x z := by
  obtain ⟨w,h0⟩ := span x x t 𝟘
  exact ⟨w,fun y => (h0 y).trans (by rw [zero_mul,add0])⟩

theorem row_target {d : F} (nd : d≠𝟘) (s : F) : ∃ t, t*d=s :=
  ⟨s * Fld.inv d,by rw [mulA,mulC (Fld.inv d),mulI nd,mul1]⟩

theorem gram_clean (r : ReturnsAt K e f o) (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (x : X) : G x x ≠ -𝟙 := fun h0 =>
  Polar.clean r.spine (links_tests r.datum).1.geometry.anchor x
    ((RayCycle.compact_link r).mp ((link x x).mpr h0))

/-- An isotropic point with a nonzero row would generate a self-link. -/
theorem zero_row (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G)
    (clean : ∀ x, G x x ≠ -𝟙) (z : G x x=𝟘) (y : X) : G x y=𝟘 := by
  rcases Fld.dec (G x y) 𝟘 with eq|ne
  · exact eq
  exfalso
  let b : F := -𝟙 + -G y y
  let c := b * Fld.inv two
  have bc : c+c=b := by
    calc
      _ = b * (two * Fld.inv two) := by unfold c; fring [two]
      _ = _ := by rw [mulI two_ne,mul1]
  have fc : c†=c := by
    unfold c b
    have self : (two : F)† = two := by
      change ((𝟙 : F) + 𝟙)† = 𝟙 + 𝟙
      rw [cjA,cj1]
    rw [cjM,self_conj_inv (n:=two) self (mulI two_ne),cjA,cjN,cjN,cj1,her]
  obtain ⟨a,ha⟩ := row_target ne c
  obtain ⟨w,p⟩ := span x y a 𝟙
  have wx : G w x = G y x := by rw [p,z,mul_zero,zero_add,one_mul]
  have wy : G w y = c + G y y := by rw [p,ha,one_mul]
  apply clean w
  have xw : G x w = G x y := by rw [←her w x,wx,her]
  have yw : G y w = c + G y y := by rw [←her w y,wy,cjA,fc,her]
  rw [p,xw,yw,ha,one_mul,←addA,bc]
  unfold b
  fring

theorem mark_anchor (r : ReturnsAt K e f o) (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G) (gen : Generated G q u v)
    (event : Release.Expands K (fun x y z => K (q x) (q y) z)) :
    G u u≠𝟘 ∧ G u v + -G v u=𝟘 ∧ G (q u) u=𝟘 ∧
    (∀ x y, G (q x) (q y)=G x y) ∧
    (∀ x y, G u u * G x y = G x u * G u y + G x (q u) * G (q u) y) := by
  have old := (Release.recover event).1
  have iso := recover_gram gen (row_multiples span)
    (fun x y => (link _ _).symm.trans ((old x y o).symm.trans (link _ _)))
  have nz := anchor_nonzero r link her gen iso (zero_row her span (gram_clean r link))
  have bal := return_balance r link her gen iso nz
  obtain ⟨orth,_,_,rows⟩ := balanced_rows her gen iso bal
  exact ⟨nz,bal,orth,iso,rows⟩

#print axioms RowSpan
#print axioms row_multiples
#print axioms row_target
#print axioms gram_clean
#print axioms zero_row
#print axioms mark_anchor
end Concise.FieldModel.EventFrame
