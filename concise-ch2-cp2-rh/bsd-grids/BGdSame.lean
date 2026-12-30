import BGdCoeff
import BGdSpans
import BGdPins
import BGdJump

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A competitor has to match two actual cells. Its depth is then
    fixed by one second difference. The consequences compare the
    original selections, coefficients and totals at every endpoint. -/
def BGdSame (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h p t s : X) : Prop :=
  ∀ E J, BGdRange Q e o p E → BGdRange Q e o p J →
    BBHit Q e o f K L E J p t → BBHit Q e o f K L E J p s →
    ∀ g, BUMask Q e o E J g →
      SameRow Q h g ∧ (∀ n x, BUCoeff Q e o A B h n x ↔ BUCoeff Q e o E J g n x) ∧
      ∀ i j G I, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        BORepeat Q e o (BUCoeff Q e o E J g) j I →
        ((∃ v, BGdJump Q e o (BOTotal Q e o G) p v ∧
               BGdJump Q e o (BOTotal Q e o I) p v) ↔ SameRow Q i j) ∧
        (SameRow Q i j →
          (∀ C, BUChain Q e o A B i C → ∃ H, BUChain Q e o E J j H ∧ ∀ x, C x ↔ H x) ∧
          (BUIndependent Q e o A B i ↔ BUIndependent Q e o E J j) ∧
          BOAgree Q e o G I ∧
          (∀ n x, BOTotal Q e o G n x ↔ BOTotal Q e o I n x) ∧
          (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOFades Q e o (BUCoeff Q e o E J g) j))

theorem bgd_same (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (hp : CountPrime Q e o p)
    (pins : BGdPins Q e o f K L A B p t s) : BGdSame Q e o f K L A B h p t s := by
  intro E J er jr atT atS g other
  obtain ⟨ae,bj⟩ := pins.2.2.2 E J er jr atT atS
  obtain ⟨hg,coeff⟩ := bgd_coeff w hA hB ae bj mask other
  have src := (bu_reading w hA hB mask).1
  have out := (bu_reading w (bgd_whole w er) (bgd_whole w jr) other).1
  have same : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o E J g) :=
    fun n a b hn nn left right => out.2.2 n n a b hn nn am_refl ((coeff n a).mp left) right
  refine ⟨hg,coeff,?_⟩
  intro i j G I left right
  have data := (bo_layer w src left).2
  have dst := (bo_layer w out right).2
  obtain ⟨a,ga⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨b,ib⟩ := dst.1 p hp.1 hp.2.1
  have index := biv_prime w src out (bu_start am_refl am_refl) (bu_start am_refl am_refl)
    same left right hp ga ib
  constructor
  · constructor
    · rintro ⟨v,l,r⟩
      exact index.mp (am_trans ((bgd_jump w data hp ga).mp l)
        (am_rev ((bgd_jump w dst hp ib).mp r)))
    intro ij
    exact ⟨b,(bgd_jump w data hp ga).mpr (index.mpr ij),(bgd_jump w dst hp ib).mpr am_refl⟩
  intro ij
  have rows := (bo_layers w src out left right ij).mpr same
  refine ⟨fun _ => bgd_spans w ae bj ij,?_,rows,(biv_exact (A:=A) (B:=B) w data dst rows).1,?_⟩
  · constructor
    · rintro ⟨C,chain⟩
      obtain ⟨H,path,_⟩ := bgd_spans w ae bj ij chain
      exact ⟨H,path⟩
    rintro ⟨H,path⟩
    obtain ⟨C,chain,_⟩ := bgd_spans w (am_rev ae) (am_rev bj) (am_rev ij) path
    exact ⟨C,chain⟩
  exact (bo_replace w src out same right ij).trans
    (bo_replace w out out (fun n _ _ hn nn => out.2.2 n n _ _ hn nn am_refl) right am_refl).symm

#print axioms BGdSame
#print axioms bgd_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
