import ClaudeDesign

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.ClaudeModel.Design
open Fld
variable {F : Type} [Fld F]

/- The least predicate on chart functionals containing evaluations at
   actual chart points and closed under addition and norm scaling. -/
def Positive (A : (Pt F → F) → F) :=
  ∀ S : ((Pt F → F) → F) → Prop,
    (∀ z, S (fun f => f z)) →
    (∀ B C, S B → S C → S (fun f => B f + C f)) →
    (∀ a : F, ∀ B, S B → S (fun f => a * a† * B f)) → S A

def transport (L : (P3 F → F) → F) (point : P3 F → Pt F) (weight : P3 F → F) :=
  fun f : Pt F → F => L (fun z => weight z * (weight z)† * f (point z))

theorem transported {L : (P3 F → F) → F} (pos : PosComb L)
    (point : P3 F → Pt F) (weight : P3 F → F) : Positive (transport L point weight) := by
  intro S atPoint plus scale
  induction pos with
  | point z => exact scale (weight z) _ (atPoint (point z))
  | add _ _ a b => exact plus _ _ a b
  | scale c _ a => exact scale c _ a

theorem on_projective {A : (Pt F → F) → F} (p : Positive A) :
    PosComb (fun f => A (fun z => f (up z))) :=
  p (fun B => PosComb (fun f => B (fun z => f (up z))))
    (fun z => .point (up z)) (fun _ _ a b => .add a b) (fun c _ a => .scale c a)

theorem respects {A : (Pt F → F) → F} (p : Positive A)
    (f g : Pt F → F) (eq : ∀ z, f z=g z) : A f=A g := by
  refine p (fun B => B f=B g) eq (fun B C a b => (congrArg (fun x => x + C f) a).trans
    (congrArg (fun y => B g + y) b)) ?_
  exact fun c _ a => congrArg (fun x => c * c† * x) a

def normalize (v : P3 F) : Pt F :=
  (Fld.inv v.1 * v.2.1, Fld.inv v.1 * v.2.2)

theorem scale_left (v y : P3 F) (p : v.1 ≠ 𝟘) :
    hh v y = v.1 * hh (up (normalize v)) y := by
  have k (x : F) : v.1 * (Fld.inv v.1 * x) = x := by
    rw [← mulA,mulI p,one_mul]
  show _ = v.1 * (𝟙 * y.1† + Fld.inv v.1 * v.2.1 * y.2.1† + Fld.inv v.1 * v.2.2 * y.2.2†)
  rw [mulD,mulD,one_mul,← mulA _ _ y.2.1†,k,← mulA _ _ y.2.2†,k]
  rfl

theorem flip_hh (x y : P3 F) : (hh x y)† = hh y x := by xring [hh]

theorem normalized_value (x v y : P3 F) (p : v.1 ≠ 𝟘) :
    cu v.1 * (cu v.1)† * (kk x (up (normalize v)) * kk (up (normalize v)) y) =
      kk x v * kk v y := by
  have e : hh x v = v.1† * hh x (up (normalize v)) := by
    rw [← flip_hh v x,scale_left v x p,cjM,flip_hh]
  unfold kk
  rw [e,scale_left v y p]
  xring [cu]

#print axioms Positive
#print axioms transport
#print axioms transported
#print axioms on_projective
#print axioms respects
#print axioms normalize
#print axioms scale_left
#print axioms flip_hh
#print axioms normalized_value
end Concise.ClaudeModel.Design
