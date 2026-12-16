import GaugeMass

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

/-- Every positive exact angular law can be put on the very samples
    used for homogeneous reproduction. The projected chart measure is
    unchanged. The first homogeneous coordinate reads the freely
    attached phase, not a function of the normalized point. -/
theorem gauge_lift (pos : Design.Positive A)
    (rep : Design.AverageLaw compactPoint A)
    (hom : ∀ x y, A (fun v => kk x (up v) * kk (up v) y) = kk x y)
    (ph : Design.Positive H) (U : Pt F → F)
    (ang : Angular (fun f => H (fun v => f (U v)))) :
    ∃ B : (P3 F → F) → F, PosComb B ∧ Reproduces B ∧
      (∀ f : Pt F → F, B (fun w => f (Design.normalize w)) = A f) ∧
      (∀ g : F → F, four * B (fun w => g w.1) = H (fun v => g (U v))) ∧
      (∀ f : P3 F → F, four * B f =
        H (fun v => A (fun a => f (act (U v) (up a))))) := by
  let C := fun f : P3 F → F => H (fun v => A (fun a => f (act (U v) (up a))))
  have posC : PosComb C := by
    refine ph (fun D => PosComb (fun f => D (fun v => A (fun a => f (act (U v) (up a))))))
      ?_ (fun _ _ l r => .add l r) (fun k _ l => .scale k l)
    intro v
    exact pos (fun D => PosComb (fun f => D (fun a => f (act (U v) (up a)))))
      (fun a => .point (act (U v) (up a))) (fun _ _ l r => .add l r)
      (fun k _ l => .scale k l)
  let B := fsc (inv two) C
  have times (f : P3 F → F) : four * B f = C f := by
    have half : two * inv (two : F) = 𝟙 := mulI two_ne
    have fix := self_conj_inv (by xring [two]) half
    unfold B fsc
    rw [fix]
    refine Eq.trans (b:=(two * inv two) * (two * inv two) * C f) ?_ ?_
    · xring [four]
    rw [half,one_mul,one_mul]
  obtain ⟨S,M,p,h,e,u,_⟩ := unit_support ph U ang
  have constant (f : P3 F → F) (q : F)
      (same : ∀ z, z*z† = 𝟙 → A (fun a => f (act z (up a))) = q) :
      B f = q := by
    apply mul_cancel (show (four : F) ≠ 𝟘 from mul_ne two_ne two_ne)
    rw [times]
    refine (e (fun z => A (fun a => f (act z (up a))))).symm.trans ?_
    refine (agree p _ (fun _ => q) (fun z sz => same z (u z sz))).trans ?_
    rw [(moments p h).1,mulC]
  refine ⟨B,.scale _ posC,?_,?_,?_,times⟩
  · intro x y
    apply constant
    intro z uz
    exact (Design.respects pos _ _ (fun a => gauge_cancel uz x y (up a))).trans (hom x y)
  · intro f
    apply constant
    intro z uz
    exact Design.respects pos _ _ (fun a => congrArg f (gauge_normalize uz a))
  intro g
  rw [times]
  apply Design.respects ph
  intro v
  change A (fun _ => g (U v * 𝟙)) = g (U v)
  rw [gauge_chart_mass pos rep,mul1]

#print axioms gauge_lift
end Concise.FieldModel.AngularRead
