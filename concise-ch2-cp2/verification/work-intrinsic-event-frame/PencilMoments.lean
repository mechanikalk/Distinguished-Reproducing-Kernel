import SliceBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {A : (Pt F → F) → F} {B : (P3 F → F) → F}

/-- Extract one mixed coefficient by the odd cubic difference. -/
theorem pencil_image (lin : Linear B) (rep : Reproduces B) (s t : F) :
    B (fun z => (z.1*z.1*z.2.1)† * cu (z.1*s + z.2.1*t)) = s*s*t := by
  let y : P3 F := (s†,t†,𝟘)
  have eval (r q : F) : kk (r,q,𝟘) y = cu (r*s + q*t) := by
    dsimp only [kk,hh,y]; xring [cu]
  apply mul_cancel six_ne
  refine (lin.smul six _).symm.trans ((lin.ext _ _ ?_).trans ((lin3 lin 𝟙 (-𝟙) (-two)
    (fun z => kk (𝟙,𝟙,𝟘) z * kk z y)
    (fun z => kk (𝟙,-𝟙,𝟘) z * kk z y)
    (fun z => kk (𝟘,𝟙,𝟘) z * kk z y)).trans ?_))
  · intro z
    have k : kk z y = cu (z.1*s + z.2.1*t) := by dsimp only [kk,hh,y]; xring [cu]
    rw [k]
    have diff (r : F) :
        six*((z.1*z.1*z.2.1)†*r) = 𝟙*(kk (𝟙,𝟙,𝟘) z*r) +
          (-𝟙)*(kk (𝟙,-𝟙,𝟘) z*r) + (-two)*(kk (𝟘,𝟙,𝟘) z*r) := by
      xring [kk,hh,cu,six,two,three]
    exact (diff _).trans (addA _ _ _)
  rw [rep,rep,rep,eval,eval,eval]
  xring [cu,six,two,three]

theorem pencil_moments (lin : Linear B) (rep : Reproduces B) :
    six*B (fun z => (z.1*z.1*z.2.1)†*(z.1*z.1*z.2.1)) = two ∧
    B (fun z => (z.1*z.1*z.2.1)†*(z.1*z.2.1*z.2.1)) = 𝟘 ∧
    B (fun z => (z.1*z.1*z.2.1)†*cu z.2.1) = 𝟘 := by
  let k := fun s t : F => fun z : P3 F => (z.1*z.1*z.2.1)† * cu (z.1*s + z.2.1*t)
  have diff (s t : F) : B (k s t) = s*s*t := pencil_image lin rep s t
  refine ⟨?_,?_,?_⟩
  · refine (lin.smul six _).symm.trans ((lin.ext _ _ ?_).trans
      ((lin3 lin 𝟙 (-𝟙) (-two) (k 𝟙 𝟙) (k 𝟙 (-𝟙)) (k 𝟘 𝟙)).trans ?_))
    · intro z
      dsimp only [k]; xring [cu,six,two,three]
    rw [diff,diff,diff]
    xring [two]
  · apply mul_cancel six_ne
    refine (lin.smul six _).symm.trans ((lin.ext _ _ ?_).trans
      ((lin3 lin 𝟙 𝟙 (-two) (k 𝟙 𝟙) (k 𝟙 (-𝟙)) (k 𝟙 𝟘)).trans ?_))
    · intro z
      dsimp only [k]; xring [cu,six,two,three]
    rw [diff,diff,diff]
    xring [two]
  refine (lin.ext _ _ ?_).trans ((diff 𝟘 𝟙).trans ?_)
  · intro z
    dsimp only [k]; xring [cu]
  xring

#print axioms pencil_image
#print axioms pencil_moments
end Concise.FieldModel.AngularRead
