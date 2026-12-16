import NativeChartReadout

/-! Transport the original typed chart proposal through readout. For an
arbitrary corresponding carried kernel, the same predecessor and successor
satisfy the native event exactly when they satisfy the original exact return.
The original extra predicate and all admitted states survive both directions. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace Concise.NativeChartComparison
open NativeCauchyComplexEquivalence
open NativeSelection (Vec)
open Drk.FPL.CommutatorSelection (tangentGenerator)
open Drk.DRK (ClosureProposal)
variable {m : Nat} {face : Bool} {S : Type} {u v : Vec m}

theorem maps_iff (face : Bool) (u v : Vec m) :
    NativeSelection.MapsChart face u v ↔
      ChartAdmission.MapsChart face m (tangentGenerator (readVec u) (readVec v)) := by
  constructor
  · intro h z hz
    obtain ⟨x,hx⟩ := (vecEquiv m).surjective z
    change readVec x = z at hx
    subst z
    rw [← read_generator,← chart_iff]
    exact h x ((chart_iff _ _).mpr hz)
  · intro h x hx
    rw [chart_iff,read_generator]
    exact h _ ((chart_iff _ _).mp hx)

theorem mapped_readout (h : NativeSelection.MapsChart face u v)
    (x : NativeSelection.ChartPoint face m) :
    chartEquiv face m (NativeSelection.mapped h x) =
      ChartAdmission.chartMap face m (tangentGenerator (readVec u) (readVec v))
        ((maps_iff face u v).mp h) (chartEquiv face m x) :=
  Subtype.ext (read_generator u v x.val)

def Agrees (K : NativeSelection.ChartKernel face m) (L : ChartAdmission.ChartKernel face m) : Prop :=
  ∀ x y, readout (K x y) = L (chartEquiv face m x) (chartEquiv face m y)

def readKernel (K : NativeSelection.ChartKernel face m) : ChartAdmission.ChartKernel face m :=
  fun x y => readout (K ((chartEquiv face m).symm x) ((chartEquiv face m).symm y))

def liftKernel (L : ChartAdmission.ChartKernel face m) : NativeSelection.ChartKernel face m :=
  fun x y => fromComplex (L (chartEquiv face m x) (chartEquiv face m y))

theorem agrees_read (K : NativeSelection.ChartKernel face m) : Agrees K (readKernel K) := by
  intro x y
  simp only [readKernel,Equiv.symm_apply_apply]

theorem agrees_lift (L : ChartAdmission.ChartKernel face m) : Agrees (liftKernel L) L :=
  fun _ _ => readout_fromComplex _

def kernelEquiv (face : Bool) (m : Nat) :
    NativeSelection.ChartKernel face m ≃ ChartAdmission.ChartKernel face m where
  toFun := readKernel
  invFun := liftKernel
  left_inv K := by
    funext x y
    simp only [liftKernel,readKernel,Equiv.symm_apply_apply,fromComplex_readout]
  right_inv L := by
    funext x y
    simp only [liftKernel,readKernel,Equiv.apply_symm_apply,readout_fromComplex]

theorem canonical_iff {K : NativeSelection.ChartKernel face m} {L : ChartAdmission.ChartKernel face m}
    (h : Agrees K L) :
    K = NativeSelection.canonical face m ↔ L = ChartAdmission.canonical face m := by
  constructor
  · intro hk
    subst K
    funext x y
    obtain ⟨a,rfl⟩ := (chartEquiv face m).surjective x
    obtain ⟨b,rfl⟩ := (chartEquiv face m).surjective y
    exact (h a b).symm.trans (canonical_readout face a b)
  · intro hl
    subst L
    funext x y
    exact readout_injective ((h x y).trans (canonical_readout face x y).symm)

variable {K : S → NativeSelection.ChartKernel face m} {L : S → ChartAdmission.ChartKernel face m}

theorem returned_agrees (h : NativeSelection.MapsChart face u v)
    (p : S) (hk : Agrees (K p) (L p)) :
    Agrees (fun x y => K p (NativeSelection.mapped h x) (NativeSelection.mapped h y))
      (ChartAdmission.returnedKernel face m (readVec u) (readVec v) L
        ((maps_iff face u v).mp h) p) := by
  intro x y
  rw [hk,mapped_readout,mapped_readout]
  rfl

theorem event_iff (u v : Vec m) (extra : S → Prop) (next : S → S)
    (p s : S) (hk : Agrees (K p) (L p)) :
    NativeSelection.Event face u v K next p s ↔
      (ChartAdmission.proposal face m (readVec u) (readVec v) L extra next).ExactReturn p s := by
  classical
  constructor
  · rintro ⟨h,hout⟩
    have hm := (maps_iff face u v).mp h
    have he := (canonical_iff (returned_agrees h p hk)).mp (congrArg Prod.fst hout)
    have hs : next p=s := congrArg Prod.snd hout
    simp only [ClosureProposal.ExactReturn,ChartAdmission.proposal,dif_pos hm]
    exact congrArg some (Prod.ext he hs)
  · intro hout
    have hm := (ChartAdmission.wellDefined_iff face m (readVec u) (readVec v) L extra next p).mp
      ((ChartAdmission.proposal face m (readVec u) (readVec v) L extra next).exactReturn_wellDefined hout)
    have h := (maps_iff face u v).mpr hm
    have hp : (ChartAdmission.returnedKernel face m (readVec u) (readVec v) L hm p,next p) =
        (ChartAdmission.canonical face m,s) := by
      apply Option.some.inj
      simpa only [ClosureProposal.ExactReturn,ChartAdmission.proposal,dif_pos hm] using hout
    have hs : next p = s := congrArg Prod.snd hp
    exact ⟨h,Prod.ext ((canonical_iff (returned_agrees h p hk)).mpr (congrArg Prod.fst hp)) hs⟩

def originalDomain {extra : S → Prop} {next : S → S}
    (same : ∀ p, Agrees (K p) (L p)) (D : NativeSelection.Domain face u v K extra next) :
    (ChartAdmission.proposal face m (readVec u) (readVec v) L extra next).AdmittedDomain where
  admitted := D.admitted
  wellDefined := fun {p} hp =>
    (ChartAdmission.wellDefined_iff face m _ _ L extra next p).mpr
      ((maps_iff face u v).mp (D.defined p hp))
  carries := fun {p} hp => ⟨(canonical_iff (same p)).mp (D.carries p hp).1,(D.carries p hp).2⟩
  prior := by
    intro s hs
    obtain ⟨p,hp,hout⟩ := D.prior s hs
    exact ⟨p,hp,(event_iff u v extra next p s (same p)).mp hout⟩

def nativeDomain (u v : Vec m) {extra : S → Prop} {next : S → S}
    (same : ∀ p, Agrees (K p) (L p))
    (D : (ChartAdmission.proposal face m (readVec u) (readVec v) L extra next).AdmittedDomain) :
    NativeSelection.Domain face u v K extra next where
  admitted := D.admitted
  defined := fun p hp => (maps_iff face u v).mpr
    ((ChartAdmission.wellDefined_iff face m _ _ L extra next p).mp (D.wellDefined hp))
  carries := fun p hp => ⟨(canonical_iff (same p)).mpr (D.carries hp).1,(D.carries hp).2⟩
  prior := by
    intro s hs
    obtain ⟨p,hp,hout⟩ := D.prior hs
    exact ⟨p,hp,(event_iff u v extra next p s (same p)).mpr hout⟩

end Concise.NativeChartComparison
