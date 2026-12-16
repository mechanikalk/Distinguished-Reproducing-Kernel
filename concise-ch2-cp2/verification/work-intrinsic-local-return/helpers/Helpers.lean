import Concise
import Lean

/-! A fresh proof of each archived helper. The notation below reads only
    the type of the specified declaration. Every resulting type is checked
    against the old kernel expression again in the replay. -/
set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option linter.all false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

namespace Concise.HelperRepair

open Lean Elab Term Meta in
elab "helperType% " n:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  return (← getConstInfo name).type

universe u u_1

/-- A nonzero remainder proves strict decrease without a quotient
    simplifier or a comparison of two arithmetic propositions. -/
theorem divDrop (n d : Nat) (pos : 0 < d) (nz : n % d ≠ 0) : n / d < n := by
  have low : n / d ≤ d * (n / d) := by
    have sub := Nat.mul_le_mul_right (n / d) pos
    rw [Nat.one_mul] at sub
    exact sub
  have hi := Nat.lt_add_of_pos_right (n := d * (n / d)) (Nat.pos_of_ne_zero nz)
  have eq := ConstructiveRoundtrip.division_decomposition n d pos
  have goal := Nat.lt_of_le_of_lt low hi
  rw [eq] at goal
  exact goal

theorem boundDrop (n : Nat) : n < 3 + (n+1) + 1 + 1 + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ n) (Nat.le_trans (Nat.le_add_left (n+1) 3)
    (Nat.le_add_right _ 2)))

open Drk.Logicality.NativeArithmetic (ATerm NFormula)
open ConstructiveScope

/- Course-of-values recursion from the earlier scope proof.
   It supplies the dependent-pair case in the historical helper inventory. -/
theorem helperOut {i : Nat} {xs : List Nat} (h : (!member i xs) = true) : i ∉ xs := by
  intro mem
  rw [(member_iff i xs).mpr mem] at h
  exact Bool.noConfusion h
theorem helperSupport (φ : NFormula) (h : traceSupported φ = true) : Supported φ := by
  refine NFormula.brecOn (motive := fun ψ => traceSupported ψ = true → Supported ψ) φ ?_ h
  intro ψ ih
  cases ψ with
  | equal a b => exact fun _ => .equal a b
  | conj a b =>
    intro chk
    have g := ConstructiveSoundness.and_true (traceSupported a) (traceSupported b) chk
    exact .conj (ih.1.1 g.1) (ih.2.1 g.2)
  | disj a b =>
    intro chk
    have g := ConstructiveSoundness.and_true (traceSupported a) (traceSupported b) chk
    exact .disj (ih.1.1 g.1) (ih.2.1 g.2)
  | existsReg i body => exact fun chk => .existsReg i (ih.1 chk)
  | neg a =>
    cases a <;> intro chk <;> try exact Bool.noConfusion chk
    case equal a b => exact .notEqual _ _
    case existsReg i body =>
      cases body <;> try exact Bool.noConfusion chk
      case equal a b =>
        cases a <;> try exact Bool.noConfusion chk
        case plus a c =>
          cases a <;> try exact Bool.noConfusion chk
          case plus a r =>
            cases r <;> try exact Bool.noConfusion chk
            case ref r =>
              cases c <;> try exact Bool.noConfusion chk
              case lit m =>
                cases m <;> try exact Bool.noConfusion chk
                case succ m =>
                  cases m <;> try exact Bool.noConfusion chk
                  change (decide (r = i) && !(member i (termRegisters a)) &&
                    !(member i (termRegisters b))) = true at chk
                  obtain ⟨e,hb⟩ := ConstructiveSoundness.and_true _ _ chk
                  obtain ⟨g,ha⟩ := ConstructiveSoundness.and_true _ _ e
                  have ri := of_decide_eq_true g
                  subst r
                  exact .notLess i a b (helperOut ha) (helperOut hb)
      case conj a b =>
        cases a <;> try exact Bool.noConfusion chk
        case neg a =>
          cases a <;> try exact Bool.noConfusion chk
          case existsReg k a =>
            cases a <;> try exact Bool.noConfusion chk
            case equal a s =>
              cases a <;> try exact Bool.noConfusion chk
              case plus a c =>
                cases a <;> try exact Bool.noConfusion chk
                case plus bound r =>
                  cases r <;> try exact Bool.noConfusion chk
                  case ref r =>
                    cases c <;> try exact Bool.noConfusion chk
                    case lit m =>
                      cases m <;> try exact Bool.noConfusion chk
                      case succ m =>
                        cases m <;> try exact Bool.noConfusion chk
                        cases s <;> try exact Bool.noConfusion chk
                        case ref s =>
                          cases b <;> try exact Bool.noConfusion chk
                          case neg row =>
                            change (decide (r = k) && decide (s = i) && decide (k ≠ i) &&
                              !(member i (termRegisters bound)) &&
                              !(member k (termRegisters bound)) && traceSupported row) = true at chk
                            obtain ⟨e,hr⟩ := ConstructiveSoundness.and_true _ _ chk
                            obtain ⟨d,hk⟩ := ConstructiveSoundness.and_true _ _ e
                            obtain ⟨c,hi⟩ := ConstructiveSoundness.and_true _ _ d
                            obtain ⟨b,ne⟩ := ConstructiveSoundness.and_true _ _ c
                            obtain ⟨eqr,eqs⟩ := ConstructiveSoundness.and_true _ _ b
                            have rk := of_decide_eq_true eqr
                            have si := of_decide_eq_true eqs
                            subst r
                            subst s
                            exact .bounded i k bound (of_decide_eq_true ne)
                              (helperOut hi) (helperOut hk) (ih.2.2.2.2.1 hr)


theorem helper001 : helperType% Concise.AffineStabilizerMoment.feature._proof_1 :=
  ⟨by decide⟩

theorem helper002 : helperType% Concise.CommutatorSpread.commutatorSpread._proof_1 :=
  helper001

theorem helper003 : helperType% Concise.CompactProjectionOptimality.feature._proof_1 :=
  helper001

theorem helper004 : helperType% Concise.HyperbolicMetric.distance._proof_1 :=
  helper001

theorem helper005 : helperType% Concise.HyperbolicPositiveCone.tailFeature._proof_1 :=
  helper001

theorem helper006 : helperType% Concise.HyperbolicTriangle.vectorDistance._proof_1 :=
  helper001

theorem helper007 : helperType% Concise.RadialMoment.compactRadius._proof_1 :=
  helper001

theorem helper008 : helperType% Concise.TrianglePhase.first._proof_1 :=
  helper001

theorem helper009 : helperType% Concise.AffineStabilizerMoment.includeTail._proof_1 :=
  ⟨fun h => Nat.noConfusion h⟩

theorem helper010 : helperType% Concise.CubicBridge.monomial._proof_1 :=
  helper009

theorem helper011 : helperType% Concise.ExteriorGeometry.crossAlternating._proof_2 :=
  helper009

theorem helper012 : helperType% Concise.HermitianCycles.affineLift._proof_1 :=
  helper009

theorem helper013 : helperType% Concise.HyperbolicMetric.affinePoint._proof_1 :=
  helper009

theorem helper014 : helperType% Concise.HyperbolicTopology.Ball._proof_1 :=
  helper009

theorem helper015 : helperType% Concise.NativeCompanionMeaning.CompanionRelation._proof_1 :=
  helper009

theorem helper016 : helperType% Concise.NativeExpansionMeaning.row._proof_1 :=
  helper009

theorem helper017 : helperType% Concise.NativeFrameKernelMeaning.valuation._proof_1 :=
  helper009

theorem helper018 : helperType% Concise.NativeKernelReturnMeaning.valuation._proof_1 :=
  helper009

theorem helper019 : helperType% Concise.NoncompactPairing.tail._proof_1 :=
  helper009

theorem helper020 : helperType% Concise.NoncompactPairingMember.TableCompatible._proof_1 :=
  helper009

theorem helper021 : helperType% Concise.PairingMember.TableCompatible._proof_1 :=
  helper009

theorem helper022 : helperType% Concise.PhasePairingMember.TableCompatible._proof_1 :=
  helper009

theorem helper023 : helperType% Concise.RadialMoment.radialLift._proof_1 :=
  helper009

theorem helper024 : helperType% Concise.SignedMetricReadout.Ball._proof_1 :=
  helper009

theorem helper025 : helperType% Concise.AffineStabilizerMoment.tail._proof_1 :=
  ⟨fun h => Nat.noConfusion h⟩

theorem helper026 : helperType% Concise.CarriedArithmetic.stateFrame._proof_1 :=
  helper025

theorem helper027 : helperType% Concise.CarriedInterpretation.Representative._proof_1 :=
  helper025

theorem helper028 : helperType% Concise.CrossPole.alternatingProduct._proof_1 :=
  helper025

theorem helper029 : helperType% Concise.ExteriorGeometry.fromCross._proof_2 :=
  helper025

theorem helper030 : helperType% Concise.FieldIncidenceSolution.StateFinite._proof_1 :=
  helper025

theorem helper031 : helperType% Concise.FrameCompletionExtension.replace._proof_1 :=
  helper025

theorem helper032 : helperType% Concise.GramTriangle.normalizedGramDeterminant._proof_1 :=
  helper025

theorem helper033 : helperType% Concise.HermitianCycles.signedHermitian._proof_1 :=
  helper025

theorem helper034 : helperType% Concise.HyperbolicPositiveCone.tailFeature._proof_2 :=
  helper025

theorem helper035 : helperType% Concise.HyperbolicTopology.chartRaw._proof_1 :=
  helper025

theorem helper036 : helperType% Concise.NativeQuadranceMeaning.valuation._proof_1 :=
  helper025

theorem helper037 : helperType% Concise.ProjectiveArithmetic.Number._proof_1 :=
  helper025

theorem helper038 : helperType% Concise.ProjectiveFrameCalibration.heightCoefficient._proof_1 :=
  helper025

theorem helper039 : helperType% Concise.TraceProjectors.dualRow._proof_1 :=
  helper025

theorem helper040 : helperType% Concise.TrianglePhase.pairPacket._proof_1 :=
  helper025

theorem helper041 : helperType% Concise.ArbitraryHermitianGeometry.exteriorCoordinates._proof_2 :=
  Finite.intro (Equiv.refl (Fin 3))

theorem helper042 : helperType% Concise.ExteriorGeometry.standardVolume._proof_1 :=
  helper041

theorem helper043 : helperType% Concise.ArbitraryHermitianGeometry.represented_plane_eq_polar._simp_1_1 :=
  by intros; rfl

theorem helper044 : helperType% Concise.ExteriorGeometry.representedPlane_eq_polarKernel._simp_1_1 :=
  helper043

theorem helper045 : helperType% Concise.HermitianCycles.triangle_phase_orbit_range._simp_1_1 :=
  helper043

theorem helper046 : helperType% Concise.ArbitraryHermitianGeometry.represented_plane_eq_polar._simp_1_2 :=
  by intros; rfl

theorem helper047 : helperType% Concise.ExteriorGeometry.representedPlane_eq_polarKernel._simp_1_2 :=
  helper046

theorem helper048 : helperType% Concise.HermitianCycles.triangle_phase_orbit_range._simp_1_2 :=
  helper046

theorem helper049 : helperType% Concise.ClosedProjectorCycles.closed_cycle_projector_trace._proof_1_1 :=
  Nat.not_lt_zero _

theorem helper050 : helperType% Concise.CompatibleLogic.atom_complement_iff._simp_1_2 :=
  by intros; rfl

theorem helper051 : helperType% Concise.CompatibleLogic.frame_vectors_orthogonal._simp_1_1 :=
  helper050

theorem helper052 : helperType% Concise.CompatibleLogic.atom_disjunction_iff._simp_1_2 :=
  by intros; rfl

theorem helper053 : helperType% Concise.CompatibleLogic.coordinateSubspace_empty._simp_1_1 :=
  by intros; rfl

theorem helper054 : helperType% Concise.CompatibleLogic.finite_context._simp_1_2 :=
  by intros; rfl

theorem helper055 : helperType% Concise.ConstructiveCodecs.decodeAProofFuel_eq._proof_1_1 :=
  Nat.not_lt_zero

theorem helper056 : helperType% Concise.ConstructiveCodecs.decodeATermFuel_eq._proof_1_1 :=
  helper055

theorem helper057 : helperType% Concise.ConstructiveCodecs.decodeNFormulaFuel_eq._proof_1_1 :=
  helper055

theorem helper058 : helperType% Concise.ConstructiveCodecs.decodeNProofFuel_eq._proof_1_1 :=
  helper055

theorem helper059 : helperType% Concise.ConstructiveCodecs.decodeAProofFuel_eq._proof_1_5 :=
  fun _ n nz fail => fail (divDrop n 8 (by decide) nz)

theorem helper060 : helperType% Concise.ConstructiveCodecs.decodeAProofFuel_eq._proof_1_6 :=
  fun _ _ h k deny => deny (Nat.lt_of_lt_of_le k (Nat.le_of_lt_succ h))

theorem helper061 : helperType% Concise.ConstructiveCodecs.decodeAProofFuel_eq._proof_1_7 :=
  fun _ _ h k deny => deny (Nat.lt_of_le_of_lt k h)

theorem helper062 : helperType% Concise.ConstructiveCodecs.decodeAProofFuel_eq._proof_1_8 :=
  fun _ _ h k deny => deny (Nat.lt_of_le_of_lt k h)

theorem helper063 : helperType% Concise.ConstructiveCodecs.decodeAProofFuel_eq._proof_1_9 :=
  fun _ _ h k deny => deny (Nat.lt_of_le_of_lt k h)

theorem helper064 : helperType% Concise.ConstructiveCodecs.decodeATermFuel_eq._proof_1_5 :=
  fun _ n nz _ fail => fail (divDrop n 4 (by decide) nz)

theorem helper065 : helperType% Concise.ConstructiveCodecs.decodeATermFuel_eq._proof_1_6 :=
  fun _ _ h k t deny => deny (Nat.lt_of_le_of_lt t (Nat.lt_of_lt_of_le k (Nat.le_of_lt_succ h)))

theorem helper066 : helperType% Concise.ConstructiveCodecs.decodeATermFuel_eq._proof_1_7 :=
  fun _ _ h k t deny => deny (Nat.lt_of_le_of_lt t (Nat.lt_of_lt_of_le k (Nat.le_of_lt_succ h)))

theorem helper067 : helperType% Concise.ConstructiveCodecs.decodeNFormulaFuel_eq._proof_1_5 :=
  fun _ n nz fail => fail (divDrop n 5 (by decide) nz)

theorem helper068 : helperType% Concise.ConstructiveCodecs.decodeNFormulaFuel_eq._proof_1_6 :=
  fun _ _ h k deny => deny (Nat.lt_of_lt_of_le k (Nat.le_of_lt_succ h))

theorem helper069 : helperType% Concise.ConstructiveCodecs.decodeNFormulaFuel_eq._proof_1_7 :=
  fun _ _ h k deny => deny (Nat.lt_of_le_of_lt k h)

theorem helper070 : helperType% Concise.ConstructiveCodecs.decodeNFormulaFuel_eq._proof_1_8 :=
  fun _ _ h k deny => deny (Nat.lt_of_le_of_lt k h)

theorem helper071 : helperType% Concise.ConstructiveCodecs.decodeNProofFuel_eq._proof_1_5 :=
  fun _ n nz fail => fail (divDrop n 7 (by decide) nz)

theorem helper072 : helperType% Concise.ConstructiveCodecs.decodeNProofFuel_eq._proof_1_6 :=
  fun _ _ h k t deny => deny (Nat.lt_of_le_of_lt t (Nat.lt_of_lt_of_le k (Nat.le_of_lt_succ h)))

theorem helper073 : helperType% Concise.ConstructiveCodecs.decodeNProofFuel_eq._proof_1_7 :=
  fun _ _ h k t deny => deny (Nat.lt_of_le_of_lt t (Nat.lt_of_lt_of_le k (Nat.le_of_lt_succ h)))

theorem helper074 : helperType% Concise.ConstructiveCodecs.decodeNProofFuel_eq._proof_1_8 :=
  fun _ _ h k deny => deny (Nat.lt_of_le_of_lt k h)

theorem helper075 : helperType% Concise.ConstructiveCodecs.decodeNProofFuel_eq._proof_1_9 :=
  fun _ _ h k deny => deny (Nat.lt_of_le_of_lt k h)

theorem helper076 : helperType% Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_2 :=
  fun _ _ _ _ _ h deny => deny (Nat.le_of_not_lt h)

theorem helper077 : helperType% Concise.ConstructiveScope.derivation._proof_1_2 :=
  helper076

theorem helper078 : helperType% Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_3 :=
  by intro N a b h deny; subst N; exact deny (Nat.lt_succ_of_le (Nat.le_add_right _ _))

theorem helper079 : helperType% Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_4 :=
  by intro N a b h deny; subst N; exact deny (Nat.lt_succ_of_le (Nat.le_add_left _ _))

theorem helper080 : helperType% Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_5 :=
  by intro N body h deny; subst N; exact deny (Nat.lt_succ_self _)

theorem helper081 : helperType% Concise.ConstructiveCompleteness.traceSupported_derivation._proof_1_6 :=
  by intro ρ N bound row h j deny; subst N; exact deny (boundDrop _)

theorem helper082 : helperType% Concise.ConstructiveScope.derivation._proof_1_10 :=
  by intro N a b h deny; subst N; exact deny (Nat.lt_succ_of_le (Nat.le_add_left _ _))

theorem helper083 : helperType% Concise.ConstructiveScope.derivation._proof_1_11 :=
  by intro N body h deny; subst N; exact deny (Nat.lt_succ_self _)

theorem helper084 : helperType% Concise.ConstructiveScope.derivation._proof_1_12 :=
  by intro ρ N bound row h j deny; subst N; exact deny (boundDrop _)

theorem helper085 : helperType% Concise.ConstructiveScope.derivation._proof_1_9 :=
  by intro N a b h deny; subst N; exact deny (Nat.lt_succ_of_le (Nat.le_add_right _ _))

theorem helper086 : helperType% Concise.ConstructiveScope.supported_of_check._unary :=
  fun x => helperSupport x.1 x.2

theorem helper087 : helperType% Concise.ConstructiveScope.traceSupported.eq_def :=
  by
  intro x
  cases x <;> try rfl
  case neg a =>
    cases a <;> try rfl
    case existsReg i body =>
      cases body <;> try rfl
      case equal a b =>
        cases a <;> try rfl
        case plus a c =>
          cases a <;> try rfl
          case plus a r =>
            cases r <;> try rfl
            case ref r =>
              cases c <;> try rfl
              case lit m =>
                cases m <;> try rfl
                case succ m =>
                  cases m <;> try rfl
      case conj a b =>
        cases a <;> try rfl
        case neg a =>
          cases a <;> try rfl
          case existsReg k a =>
            cases a <;> try rfl
            case equal a s =>
              cases a <;> try rfl
              case plus a c =>
                cases a <;> try rfl
                case plus bound r =>
                  cases r <;> try rfl
                  case ref r =>
                    cases c <;> try rfl
                    case lit m =>
                      cases m <;> try rfl
                      case succ m =>
                        cases m <;> try rfl
                        cases s <;> try rfl
                        case ref s =>
                          cases b <;> try rfl

theorem helper088 : helperType% Concise.ConstructiveScope.traceSupported.induct_unfolding :=
  by
  -- Compare a Boolean shape tag to dismiss all unsupported inputs.
  -- The structural test never evaluates a subformula's truth value.
  let shape : NFormula → Bool
    | .equal _ _ | .conj _ _ | .disj _ _ | .existsReg _ _
    | .neg (.equal _ _)
    | .neg (.existsReg _ (.conj
        (.neg (.existsReg _ (.equal (.plus (.plus _ (.ref _)) (.lit 1)) (.ref _))))
        (.neg _)))
    | .neg (.existsReg _ (.equal (.plus (.plus _ (.ref _)) (.lit 1)) _)) => true
    | _ => false
  have reject {x y : NFormula} (eq : x=y) (hx : shape x = false) (hy : shape y = true) : False :=
    Bool.noConfusion (hx.symm.trans ((congrArg shape eq).trans hy))
  intro m yes con dis ex nequal bounded nless fallback x
  refine NFormula.brecOn (motive := fun ψ => m ψ (traceSupported ψ)) x ?_
  intro ψ ih
  cases ψ with
  | equal a b => exact yes _ _
  | conj a b => exact con _ _ ih.1.1 ih.2.1
  | disj a b => exact dis _ _ ih.1.1 ih.2.1
  | existsReg i body => exact ex i body ih.1
  | neg a =>
    cases a <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
    case equal a b => exact nequal _ _
    case existsReg i body =>
      cases body <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
      case equal a b =>
        cases a <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
        case plus a c =>
          cases a <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
          case plus a r =>
            cases r <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
            case ref r =>
              cases c <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
              case lit m =>
                cases m <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
                case succ m =>
                  cases m <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
                  exact nless _ _ _ _
      case conj a b =>
        cases a <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
        case neg a =>
          cases a <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
          case existsReg k a =>
            cases a <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
            case equal a s =>
              cases a <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
              case plus a c =>
                cases a <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
                case plus bound r =>
                  cases r <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
                  case ref r =>
                    cases c <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
                    case lit m =>
                      cases m <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
                      case succ m =>
                        cases m <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
                        cases s <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
                        case ref s =>
                          cases b <;> try (apply fallback <;> intros <;> rename_i eq <;> exact reject eq rfl rfl)
                          case neg row => exact bounded _ _ _ _ _ _ ih.2.2.2.2.1

theorem helper089 : helperType% Concise.FourFamilySelection.chart_return_iff_global_return._proof_1_1 :=
  fun _ h => Nat.noConfusion h

theorem helper090 : helperType% Concise.FourFamilySelection.unitary_of_chart_return._proof_1_1 :=
  helper089

theorem helper091 : helperType% Concise.FourFamilySelection.quaternionicProposal._proof_1 :=
  fun _ h deny => deny (Nat.lt_of_lt_of_le (by decide : 0 < 2) h)

theorem helper092 : helperType% Concise.FourFamilySelection.quaternionic_no_reproduction._proof_1_1 :=
  helper091

theorem helper093 : helperType% Concise.FourFamilySelection.quaternionicProposal._proof_2 :=
  fun _ h => ⟨⟨0,Nat.lt_of_lt_of_le (by decide : 0 < 2) h⟩⟩

theorem helper094 : helperType% Concise.FourFamilySelection.quaternionic_no_reproduction._proof_1_2 :=
  fun _ h deny => deny h

theorem helper095 : helperType% Concise.FourFamilySelection.real_no_reproduction._proof_1_1 :=
  fun _ h deny => deny (Nat.succ_le_succ h)

theorem helper096 : helperType% Concise.FourFamilySelection.real_no_reproduction._proof_1_2 :=
  fun _ h deny => deny (Nat.succ_le_succ h)

theorem helper097 : helperType% Concise.GenericTraceProjectors.centered._proof_1 :=
  ⟨by decide⟩

theorem helper098 : helperType% Concise.ProjectorCovariance.rayCentered._proof_2 :=
  helper097

theorem helper099 : helperType% Concise.TraceProjectors.centered._proof_1 :=
  helper097

theorem helper100 : helperType% Concise.TrianglePhase.firstGram._proof_1 :=
  helper097

theorem helper101 : helperType% Concise.NativeGeometryCore.nonzeroPremises.eq_3 :=
  by
  intro x miss miss'
  cases x <;> try rfl
  · exact (miss _ rfl).elim
  · exact (miss' _ _ rfl).elim

theorem helper102 : helperType% Concise.NativeGeometryCore.nonzeroPremises.eq_def :=
  by intro x; cases x <;> rfl

theorem helper103 : helperType% Concise.NativeUniquePairCore.checkExistence.eq_3 :=
  by
  intro p c x y miss miss'
  cases x <;> cases y <;> try rfl
  · exact (miss rfl rfl).elim
  · exact (miss' _ _ _ _ rfl rfl).elim

theorem helper104 : helperType% Concise.NativeUniquePairCore.checkExistence.eq_def :=
  by intro p c x y; cases x <;> cases y <;> rfl

theorem helper105 : helperType% Concise.TrianglePhase.second._proof_1 :=
  ⟨by decide⟩

theorem helper106 : helperType% Concise.TrianglePhase.second._proof_2 :=
  ⟨by decide⟩

theorem helper107 : helperType% Concise.TrianglePhase.second._proof_3 :=
  ⟨by decide⟩

theorem helper108 : helperType% Concise.TrianglePhase.second._proof_4 :=
  ⟨by decide⟩

theorem helper109 : helperType% Concise.TrianglePhase.second._proof_5 :=
  ⟨by decide⟩

theorem helper110 : helperType% Concise.TrianglePhase.second._proof_6 :=
  ⟨by decide⟩

theorem helper111 : helperType% Concise.TrianglePhase.secondGram._proof_1 :=
  ⟨by decide⟩

theorem helper112 : helperType% Concise.TrianglePhase.secondGram._proof_2 :=
  ⟨by decide⟩

#print axioms divDrop
#print axioms boundDrop
#print axioms helperOut
#print axioms helperSupport
#print axioms helper001
#print axioms helper002
#print axioms helper003
#print axioms helper004
#print axioms helper005
#print axioms helper006
#print axioms helper007
#print axioms helper008
#print axioms helper009
#print axioms helper010
#print axioms helper011
#print axioms helper012
#print axioms helper013
#print axioms helper014
#print axioms helper015
#print axioms helper016
#print axioms helper017
#print axioms helper018
#print axioms helper019
#print axioms helper020
#print axioms helper021
#print axioms helper022
#print axioms helper023
#print axioms helper024
#print axioms helper025
#print axioms helper026
#print axioms helper027
#print axioms helper028
#print axioms helper029
#print axioms helper030
#print axioms helper031
#print axioms helper032
#print axioms helper033
#print axioms helper034
#print axioms helper035
#print axioms helper036
#print axioms helper037
#print axioms helper038
#print axioms helper039
#print axioms helper040
#print axioms helper041
#print axioms helper042
#print axioms helper043
#print axioms helper044
#print axioms helper045
#print axioms helper046
#print axioms helper047
#print axioms helper048
#print axioms helper049
#print axioms helper050
#print axioms helper051
#print axioms helper052
#print axioms helper053
#print axioms helper054
#print axioms helper055
#print axioms helper056
#print axioms helper057
#print axioms helper058
#print axioms helper059
#print axioms helper060
#print axioms helper061
#print axioms helper062
#print axioms helper063
#print axioms helper064
#print axioms helper065
#print axioms helper066
#print axioms helper067
#print axioms helper068
#print axioms helper069
#print axioms helper070
#print axioms helper071
#print axioms helper072
#print axioms helper073
#print axioms helper074
#print axioms helper075
#print axioms helper076
#print axioms helper077
#print axioms helper078
#print axioms helper079
#print axioms helper080
#print axioms helper081
#print axioms helper082
#print axioms helper083
#print axioms helper084
#print axioms helper085
#print axioms helper086
#print axioms helper087
#print axioms helper088
#print axioms helper089
#print axioms helper090
#print axioms helper091
#print axioms helper092
#print axioms helper093
#print axioms helper094
#print axioms helper095
#print axioms helper096
#print axioms helper097
#print axioms helper098
#print axioms helper099
#print axioms helper100
#print axioms helper101
#print axioms helper102
#print axioms helper103
#print axioms helper104
#print axioms helper105
#print axioms helper106
#print axioms helper107
#print axioms helper108
#print axioms helper109
#print axioms helper110
#print axioms helper111
#print axioms helper112
end Concise.HelperRepair

