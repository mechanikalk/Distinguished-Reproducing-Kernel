import SixRule

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.ClaudeModel.SixPhase
open Fld RingFast
variable {F : Type} [Fld F] {z r s : F}

def sixS01 (z r s : F) : (P3 F → F) → F := sample z r s fun e => fpt (𝟙, e, 𝟘)
def sixS02 (z r s : F) : (P3 F → F) → F := sample z r s fun e => fpt (𝟙, 𝟘, e)
def sixS12 (z r s : F) : (P3 F → F) → F := sample z r s fun e => fpt (𝟘, 𝟙, e)
def sixS012 (z r s : F) : (P3 F → F) → F := sample z r s fun e1 => sample z r s fun e2 => fpt (𝟙, e1, e2)

/-- Six times the reproducing functional. `hlf` is one half. -/
def sixM6 (z r s hlf : F) : (P3 F → F) → F :=
  fad (fad E1 (fad E1 E1))
    (fad (fsc hlf (fad (sixS01 z r s) (fad (sixS02 z r s) (sixS12 z r s)))) (fsc hlf (fsc hlf (sixS012 z r s))))

/-- The reproducing functional. `scale` is one sixth. -/
def sixLr (z r s hlf scale : F) : (P3 F → F) → F := D6 (fsc scale (sixM6 z r s hlf))

theorem sixLr_pos (z r s hlf scale : F) : PosComb (sixLr z r s hlf scale) := by
  have e : PosComb (E1 : (P3 F → F) → F) := .add (.point _) (.add (.point _) (.point _))
  have m : PosComb (sixM6 z r s hlf) :=
    .add (.add e (.add e e))
      (.add (.scale _ (.add (positive_sample z r s fun _ => .point _)
        (.add (positive_sample z r s fun _ => .point _) (positive_sample z r s fun _ => .point _))))
        (.scale _ (.scale _ (positive_sample z r s fun _ => positive_sample z r s fun _ => .point _))))
  have q := PosComb.scale scale m
  exact .add q (.add q (.add q (.add q (.add q q))))


open Design

theorem nodes (unit : z*z† = 𝟙) (a b : F) (f g : P3 F → F)
    (ok : ∀ z, first z ≠ 𝟘 → f z = g z) : sixLr z r s a b f = sixLr z r s a b g := by
  have y : first ((𝟘,𝟙,𝟘) : P3 F) ≠ 𝟘 := by
    have eq : -first ((𝟘,𝟙,𝟘) : P3 F) = two := by xring [first,six,two,three]
    intro h
    rw [h,neg_zero] at eq
    exact two_ne eq.symm
  have z0 : first ((𝟘,𝟘,𝟙) : P3 F) ≠ 𝟘 := by
    have eq : -first ((𝟘,𝟘,𝟙) : P3 F) = three := by xring [first,six,two,three]
    intro h
    rw [h,neg_zero] at eq
    exact three_ne eq.symm
  have e : E1 f = E1 g := by
    unfold E1 fad fpt
    rw [ok (𝟙,𝟘,𝟘) (first_unit (.inl rfl) (.inl rfl)),ok _ y,ok _ z0]
  have p : sixS01 z r s f = sixS01 z r s g :=
    support (r:=r) (s:=s) unit (fun x => fpt (𝟙,x,𝟘)) f g
      (fun x hx => ok _ (first_unit (.inr hx) (.inl rfl)))
  have q : sixS02 z r s f = sixS02 z r s g :=
    support (r:=r) (s:=s) unit (fun y => fpt (𝟙,𝟘,y)) f g
      (fun y hy => ok _ (first_unit (.inl rfl) (.inr hy)))
  have r₁ : sixS12 z r s f = sixS12 z r s g :=
    support (r:=r) (s:=s) unit (fun y => fpt (𝟘,𝟙,y)) f g (fun y hy => ok _ (first_pair hy))
  have s₁ : sixS012 z r s f = sixS012 z r s g := by
    unfold sixS012
    apply support (r:=r) (s:=s) unit
    intro x hx
    apply support (r:=r) (s:=s) unit
    exact fun y hy => ok _ (first_unit (.inr hx) (.inr hy))
  have m : sixM6 z r s a f = sixM6 z r s a g := by
    unfold sixM6 fad fsc
    dsimp only
    rw [e,p,q,r₁,s₁]
  unfold sixLr D6 fad fsc
  rw [m]

#print axioms sixS01
#print axioms sixS02
#print axioms sixS12
#print axioms sixS012
#print axioms sixM6
#print axioms sixLr
#print axioms sixLr_pos
#print axioms nodes
end Concise.ClaudeModel.SixPhase
