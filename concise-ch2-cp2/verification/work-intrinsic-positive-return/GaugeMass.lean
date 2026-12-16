import AngularOrder

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes (Entries)
open CycleForms (act)
variable {F : Type} [Fld F] {A H : (Pt F → F) → F}

/-- The origin pair fixes the mass of the affine kernel measure. -/
theorem gauge_chart_mass (pos : Design.Positive A)
    (rep : Design.AverageLaw compactPoint A) (c : F) : A (fun _ => c) = c := by
  have one : A (fun _ => 𝟙) = 𝟙 := by
    refine (Design.respects pos _ _ ?_).trans
      (((Design.chart_iff pos).mp rep po po).trans ?_)
    · intro v
      dsimp only
      rw [kk_up,kk_up]
      xring [cu,h,po]
    rw [kk_up]
    xring [cu,h,po]
  have times := (Design.on_projective pos).linear.smul c (fun _ => 𝟙)
  change A (fun _ => c*𝟙) = c*A (fun _ => 𝟙) at times
  rw [one,mul1] at times
  exact times

/-- The unscaled pushforward of this chart average cannot satisfy
    Angular. Its total mass would have to be both one and four. -/
theorem gauge_mass_mismatch (pos : Design.Positive A)
    (rep : Design.AverageLaw compactPoint A) (U : Pt F → F) :
    ¬ Angular (fun f => A (fun v => f (U v))) := by
  intro ang
  obtain ⟨_,M,p,h,e,_⟩ := unit_support pos U ang
  have eq : (four : F) = 𝟙 := by
    refine Eq.trans (b:=𝟙*four) (one_mul _).symm ?_
    exact ((moments p h).1 𝟙).symm.trans ((e _).trans (gauge_chart_mass pos rep _))
  apply three_ne (F:=F)
  calc
    _ = four + -(𝟙 : F) := by xring [two,three,four]
    _ = 𝟘 := by rw [eq,addN]

/-- Normalizing the homogeneous representative discards its unit phase. -/
theorem gauge_normalize {z : F} (uz : z*z† = 𝟙) (v : Pt F) :
    Design.normalize (act z (up v)) = v := by
  have nz : z ≠ 𝟘 := fun e => one_ne_zero (by rw [←uz,e,zero_mul])
  have step (a : F) : inv (z*𝟙)*(z*a) = a := by
    rw [mul1,←mulA,mulC (inv z),mulI nz,one_mul]
  exact pair_eq (step v.1) (step v.2)

/-- The two occurrences of the sample acquire opposite cubic phases. -/
theorem gauge_cancel {z : F} (uz : z*z† = 𝟙) (x y w : P3 F) :
    kk x (act z w) * kk (act z w) y = kk x w * kk w y := by
  have left : hh x (act z w) = z† * hh x w := by xring [hh,act,sm]
  have right : hh (act z w) y = z * hh w y := by xring [hh,act,sm]
  unfold kk
  rw [left,right]
  refine Eq.trans (b:=cu (z*z†) * (cu (hh x w) * cu (hh w y))) ?_ ?_
  · xring [cu]
  rw [uz]
  xring [cu]

#print axioms gauge_chart_mass
#print axioms gauge_mass_mismatch
#print axioms gauge_normalize
#print axioms gauge_cancel
end Concise.FieldModel.AngularRead
