import FrameArithmetic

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

open NativeIncidencePlane (Origin Radial Same)
variable {P : X → X → Prop} {k w z : X}

open PhaseGrowth FrameBridge
open Probes (Entries)
variable {B : X → Pt F}

open NativeIncidencePlane (Plus Times)

variable {A : Type} [Fld A] {H : X → X → A}

/-- Two scalar presentations of the same contact relation are
    canonically related. No function choosing representatives is used. -/
theorem align_pairings (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G)
    (other : ∀ x y, K x y o ↔ H x y= -𝟙)
    (sym : ∀ x y, (H x y)† = H y x) (rows : RowSpan H) :
    let I := fun (a : F) (b : A) => ∃ x, Radial (Links K) e x ∧ G x e=a ∧ H x e=b
    (∀ a, ∃ b, I a b) ∧ (∀ b, ∃ a, I a b) ∧
    (∀ a b c, I a b → I a c → b=c) ∧ (∀ a b c, I a c → I b c → a=b) ∧
    (∀ x y, I (G x y) (H x y)) ∧ I 𝟘 𝟘 ∧ I 𝟙 𝟙 := by
  intro I
  obtain ⟨sa,_,ua⟩ := axis_code r link her span
  obtain ⟨sb,_,ub⟩ := axis_code r other sym rows
  have all (x y) : I (G x y) (H x y) := by
    obtain ⟨z,rz,hp,_⟩ := pair_value r.spine x y
    exact ⟨z,rz,congrArg Prod.fst ((pairing_readback r link her span _ _ _).mp hp),
      congrArg Prod.fst ((pairing_readback r other sym rows _ _ _).mp hp)⟩
  refine ⟨?_,?_,?_,?_,all,?_,?_⟩
  · intro a
    obtain ⟨x,hx,k⟩ := sa a
    exact ⟨_,x,hx,k,rfl⟩
  · intro b
    obtain ⟨x,hx,k⟩ := sb b
    exact ⟨_,x,hx,rfl,k⟩
  · rintro _ _ _ ⟨x,rx,rfl,rfl⟩ ⟨y,ry,eq,rfl⟩
    exact congrArg (fun z => H z e) (ua _ _ rx ry eq.symm)
  · rintro _ _ _ ⟨x,rx,rfl,rfl⟩ ⟨y,ry,rfl,eq⟩
    exact congrArg (fun z => G z e) (ub _ _ rx ry eq.symm)
  · have z := all e f
    rw [(marked_gram r link her span).2.2.1,(marked_gram r other sym rows).2.2.1] at z
    exact z
  have un := all e e
  rw [intrinsic_length_one r link her span,intrinsic_length_one r other sym rows] at un
  exact un

theorem align_laws (r : ReturnsAt K e f o)
    (link : ∀ x y, K x y o ↔ G x y= -𝟙)
    (her : ∀ x y, (G x y)† = G y x) (span : RowSpan G)
    (other : ∀ x y, K x y o ↔ H x y= -𝟙)
    (sym : ∀ x y, (H x y)† = H y x) (rows : RowSpan H) :
    let I := fun (a : F) (b : A) => ∃ x, Radial (Links K) e x ∧ G x e=a ∧ H x e=b
    (∀ a b c d, I a b → I c d → I (a+c) (b+d) ∧ I (a*c) (b*d) ∧ I a† b†) ∧
    ∀ J : F → A → Prop, (∀ x y, J (G x y) (H x y)) →
      (∀ a b c, J a b → J a c → b=c) → ∀ a b, J a b ↔ I a b := by
  intro I
  obtain ⟨total,_,_,_,all,_⟩ := align_pairings r link her span other sym rows
  constructor
  · rintro _ _ _ _ ⟨x,rx,rfl,rfl⟩ ⟨y,ry,rfl,rfl⟩
    obtain ⟨z,hz⟩ := (Seed.moves r.spine.incidence r.spine.moves).sum_exists r.spine.origin rx ry
    obtain ⟨t,ht⟩ := r.spine.product rx ry
    obtain ⟨w,hw⟩ := adjoint_exists r.spine rx
    have p := scalar_readback r link her span rx ry
    have s := scalar_readback r other sym rows rx ry
    have read {z : X} {a : F} {b : A} (l : (G z e,G z f)=(a,𝟘))
        (k : (H z e,H z f)=(b,𝟘)) : I a b := by
      have eq1 : G z e=a := congrArg Prod.fst l
      have eq2 : H z e=b := congrArg Prod.fst k
      rw [←eq1,←eq2]
      exact all z e
    exact ⟨read ((p z).1.mp hz) ((s z).1.mp hz),
      read ((p t).2.1.mp ht) ((s t).2.1.mp ht),
      read ((p w).2.2.mp hw) ((s w).2.2.mp hw)⟩
  intro J matchAll uniq a b
  have sub {l : F} {k : A} : I l k → J l k := by
    rintro ⟨x,_,rfl,rfl⟩
    exact matchAll x e
  refine ⟨fun h0 => ?_,sub⟩
  obtain ⟨c,j⟩ := total a
  exact uniq _ _ _ (sub j) h0 ▸ j

#print axioms align_pairings
#print axioms align_laws
end Concise.FieldModel.EventFrame
