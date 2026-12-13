import PrimeTightRotation
import PrimeTightLift
import PrimePlaneScalars
import PrimeDirect

/-!
# Sharp abstract dimensions for the whole nonzero scalar action

The point group is identified with the additive residue field by an
abstract isomorphism. A faithful character gives the input to phase
descent. Only four coordinates in the allowed field are required.
This existence argument uses classical choices. It does not evaluate
the character from the public coordinates of a point.
-/

noncomputable section

namespace CompactDualSpectrum.Tight

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport (order_prime basePoint base_generates card_points)
open CompactDualSpectrum.Direct (H FiniteHarmonics FourierExpr)
open CompactDualSpectrum.Three (AffineScalars ProjectiveScalars)

local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : Fact nR.Prime := ⟨order_prime⟩

def oddPart : ℕ := (nR - 1) / 16
def phasePeriod : ℕ := 4 * oddPart

theorem oddPart_odd : Odd oddPart := Nat.odd_iff.mpr (by decide +kernel)
theorem period_eq : 4 * phasePeriod = nR - 1 := by decide +kernel
local instance : NeZero (4 * phasePeriod) := ⟨by decide +kernel⟩

theorem allowed_phase {w : ℂ} (h : PhaseOrZero phasePeriod w) : w ∈ H := by
  rcases h with h | h
  · exact h.symm ▸ H.zero_mem
  · exact Direct.H_root oddPart_odd h

/-- This is an output-by-output property. It supplies no algorithm for
selecting the constant at a point. -/
theorem allowed_syntax (z : P256.E.Point → ℂ)
    (h : ∀ P, PhaseOrZero phasePeriod (z P)) : FiniteHarmonics z := by
  intro P
  let seq : ℕ → FourierExpr × FourierExpr := fun _ => (.left, .right)
  rcases h P with h0 | hp
  · refine ⟨seq,0,.comp (.rat 0) .left .right,?_⟩
    simpa [FourierExpr.eval, Direct.Expr.eval] using h0
  · exact ⟨seq,0,.phase oddPart oddPart_odd (z P) hp,rfl⟩

/-- All nonzero scalar actions are powers of the same invertible shift.
The origin is zero. All entries are zero or roots of the indicated period. -/
structure RotationModel (v : P256.E.Point → V4) : Prop where
  inj : Function.Injective v
  origin : v 0 = 0
  values : ∀ P j, PhaseOrZero phasePeriod (v P j)
  rotation : ∃ η : ℂ, η^phasePeriod = 1 ∧
    ∀ k : ℕ, (k : ZMod nR) ≠ 0 → ∃ r : ℕ, ∀ P, (shift η ^ r) (v P) = v (k • P)

theorem rotation_model : ∃ v, RotationModel v := by
  have hg : ∀ P, P ∈ AddSubgroup.zmultiples basePoint := by
    rw [base_generates]
    exact fun _ => AddSubgroup.mem_top _
  let e : P256.E.Point ≃+ ZMod nR := (zmodAddEquivOfGenerator hg card_points).symm
  obtain ⟨χ, hχ⟩ := Plane.faithful_character (ZMod nR)
  let z (P : P256.E.Point) := χ (e P)
  have phase (u : ZMod nR) (hu : u ≠ 0) : (χ u)^(4 * phasePeriod) = 1 := by
    rw [period_eq, ← map_pow, ZMod.pow_card_sub_one_eq_one hu, map_one]
  have root (P : P256.E.Point) : PhaseOrZero (4 * phasePeriod) (z P) := by
    by_cases h : e P = 0
    · exact Or.inl (by simp only [z, h, χ.map_zero])
    · exact Or.inr (phase (e P) h)
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (4 * phasePeriod) :=
    ⟨_,Complex.isPrimitiveRoot_exp _ (NeZero.ne _)⟩
  obtain ⟨v,hv,entries,origin,_,act⟩ := phase_descent hζ z root (hχ.comp e.injective)
  refine ⟨v, hv, origin 0 (by simp [z, χ.map_zero]), entries,
    ζ^4, by rw [← pow_mul, hζ.pow_eq_one], ?_⟩
  intro k hk
  obtain ⟨r,_,hr⟩ := hζ.eq_pow_of_pow_eq_one (phase _ hk)
  refine ⟨r,fun P => act r P _ ?_⟩
  simp only [z, map_nsmul, nsmul_eq_mul, map_mul, hr]

theorem RotationModel.actions {v : P256.E.Point → V4} (h : RotationModel v)
    (k : ℕ) (hk : (k : ZMod nR) ≠ 0) :
    ∃ T : Module.End ℂ V4, Function.Bijective T ∧ ∀ P, T (v P) = v (k • P) := by
  obtain ⟨η,hη,acts⟩ := h.rotation
  obtain ⟨r,hstep⟩ := acts k hk
  have hn : η ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide +kernel : phasePeriod ≠ 0)] at hη
    exact zero_ne_one hη
  exact ⟨_,shift_pow_bijective hn r,hstep⟩

theorem RotationModel.affine {v : P256.E.Point → V4} (h : RotationModel v) :
    AffineScalars v := by
  intro k hk
  obtain ⟨T,_,ht⟩ := h.actions k hk
  exact ⟨T,0,fun P => by rw [add_zero,ht]⟩

theorem RotationModel.projective {v : P256.E.Point → V4} (h : RotationModel v) :
    ProjectiveScalars (hom ∘ v) := by
  intro k hk
  obtain ⟨T,_,ht⟩ := h.actions k hk
  exact ⟨block T,fun P => ⟨1,one_ne_zero,by simp only [Function.comp_apply,
    block_apply,ht,one_smul]⟩⟩

theorem RotationModel.on_points {v : P256.E.Point → V4} (h : RotationModel v)
    (k : ℕ) (hk : (k : ZMod nR) ≠ 0) :
    ∃ (B : Module.End ℂ (Fin 5 → ℂ)) (hB : Function.Bijective B),
      ∀ P, Projectivization.map B hB.injective (point (v P)) = point (v (k • P)) := by
  obtain ⟨T,hT,ht⟩ := h.actions k hk
  exact ⟨block T,block_bijective T hT,point_transport T v hT (fun P => k • P) ht⟩

#print axioms oddPart_odd
#print axioms period_eq
#print axioms allowed_phase
#print axioms allowed_syntax
#print axioms rotation_model
#print axioms RotationModel.actions
#print axioms RotationModel.affine
#print axioms RotationModel.projective
#print axioms RotationModel.on_points

end CompactDualSpectrum.Tight

