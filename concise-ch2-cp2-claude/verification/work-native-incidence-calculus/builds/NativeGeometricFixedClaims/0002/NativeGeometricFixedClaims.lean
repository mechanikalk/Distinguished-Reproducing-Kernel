import NativeIncidenceSupport
import NativeCycleControls
import NativeLeastUpdate

/-! Compare three notions of solution. Boolean feedback may be cyclic.
For a point assignment to describe a geometry, each bit must have the
truth value of its interpreted claim, including the dimension tests. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeGeometricClaims
open NativeGateUpdate NativeIncidenceClaims NativeClosureProof NativeIncidencePlane
open NativeSelection (Vec Joint)
open NativeRelationSelection (Relation Stable orthogonal)
variable {m : Nat} {X : Type} {Q : X → X → Prop}

def Represents (u v : Vec m) (P : Relation m) (b : Nat → Bool) :=
  ∀ i, b i=true ↔ holds u v P i

theorem boolean_iff {u v : Vec m} {P : Relation m} {b : Nat → Bool}
    (hr : Represents u v P b) :
    update theory [] b=b ↔ Stable u v P := by
  rw [← exact_iff]
  constructor
  · intro h
    refine ⟨valid _ _ _,fun i hi => ?_⟩
    have he := (hr i).mpr hi
    rw [← h] at he
    have hh := (update_true_iff _ _ _ _).mp he
    obtain ⟨r,hm,hr',ha⟩ := hh.resolve_left (List.not_mem_nil)
    exact ⟨r,hm,hr',fun j hj => (hr j).mp (ha j hj)⟩
  · rintro ⟨hv,hs⟩
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [update_true_iff,hr]
    constructor
    · rintro (hi|⟨r,hm,rfl,ha⟩)
      · contradiction
      · exact hv _ hm (fun j hj => (hr j).mp (ha j hj))
    · intro hi
      obtain ⟨r,hm,he,ha⟩ := hs i hi
      exact .inr ⟨r,hm,he,fun j hj => (hr j).mpr (ha j hj)⟩

theorem full_represents {u v : Vec m} {P : Relation m} (hs : Stable u v P) :
    Represents u v P fullBits := by
  intro i
  rw [full_true]
  constructor
  · intro hi
    exact (exact_closure .stable _).mp (List.mem_range.mpr hi) _
      (valid u v P) ((stable_iff u v P).mpr hs)
  · exact fun h => Nat.lt_of_not_ge (fun hn => large_false hn h)

theorem representative {u v : Vec m} {P : Relation m} {b : Nat → Bool}
    (hr : Represents u v P b) (hb : update theory [] b=b) : b=fullBits := by
  have hf := full_represents ((boolean_iff hr).mp hb)
  exact funext fun i => Bool.eq_iff_iff.mpr ((hr i).trans (hf i).symm)

def Realized (b : Nat → Bool) : Prop :=
  ∃ (m : Nat) (u v : Vec m) (P : Relation m), Represents u v P b

theorem only_realized (b : Nat → Bool) :
    (update theory [] b=b ∧ Realized b) ↔ b=fullBits := by
  constructor
  · rintro ⟨hb,m,u,v,P,hr⟩
    exact representative hr hb
  · rintro rfl
    have hj : Joint NativeSelection.anchor (NativeSelection.transverse 1) :=
      fun sign => NativeSelection.selected_axis sign 1 NativeCompletedPointGeometry.one_phase_unit
    have hs : Stable NativeSelection.anchor (NativeSelection.transverse 1) orthogonal :=
      (NativeRelationSelection.stable_iff _ _ _).mpr ⟨hj,rfl⟩
    exact ⟨full_fixed,2,_,_,_,full_represents hs⟩

theorem exclusions : ¬Realized emptyBits ∧ ¬Realized smallBits :=
  ⟨fun h => fixed_distinct.2.1 ((only_realized _).mp ⟨empty_fixed,h⟩),
   fun h => fixed_distinct.2.2 ((only_realized _).mp ⟨small_fixed,h⟩)⟩

def Feedback (Q : X → X → Prop) (e f : X) (q : Nat → X) : Prop :=
  ∀ i, Bit Q e (q i) ∧ Update Q e f theory [] q i (q i)

def Reports (e : X) (q : Nat → X) (u v : Vec m) (P : Relation m) : Prop :=
  ∀ i, q i=e ↔ holds u v P i

def display (C : ChartMap Q) (b : Nat → Bool) (i : Nat) := C.bitPoint (b i)

theorem feedback_iff (C : ChartMap Q) (b : Nat → Bool) :
    Feedback Q C.E C.F (display C b) ↔ update theory [] b=b := by
  constructor
  · intro h
    funext i
    exact ((C.bitPoint_eq _ _).mp ((update_iff C theory [] b i _).mp (h i).2)).symm
  · intro he i
    exact ⟨(C.bit _).mpr ⟨b i,rfl⟩,(update_iff C theory [] b i _).mpr
      (by rw [he]; rfl)⟩

theorem reports_iff (C : ChartMap Q) (b : Nat → Bool) (u v : Vec m) (P : Relation m) :
    Reports C.E (display C b) u v P ↔ Represents u v P b := by
  have ht (i : Nat) : display C b i=C.E ↔ b i=true := C.bitPoint_eq (b i) true
  exact ⟨fun h i => (ht i).symm.trans (h i),fun h i => (ht i).trans (h i)⟩

/-- A point-valued fixed assignment is unique exactly on the successful
pairs. This statement quantifies over arbitrary point assignments. -/
theorem feedback_solution (C : ChartMap Q) (q : Nat → X) (u v : Vec m) (P : Relation m) :
    (Feedback Q C.E C.F q ∧ Reports C.E q u v P) ↔
      Stable u v P ∧ q=display C fullBits := by
  constructor
  · rintro ⟨hf,hr⟩
    have h (i : Nat) := (C.bit (q i)).mp (hf i).1
    let b : Nat → Bool := fun i => Classical.choose (h i)
    have he : q=display C b := funext fun i => Classical.choose_spec (h i)
    rw [he] at hr hf
    have hb := (feedback_iff _ _).mp hf
    have ha := (reports_iff _ _ _ _ _).mp hr
    exact ⟨(boolean_iff ha).mp hb,he.trans (congrArg (display C) (representative ha hb))⟩
  · rintro ⟨h,rfl⟩
    exact ⟨(feedback_iff _ _).mpr full_fixed,(reports_iff _ _ _ _ _).mpr (full_represents h)⟩

theorem seeded_fixed (C : ChartMap Q) (s : Start) (i : Nat) :
    let q := display C (bits (conclusions s))
    Update Q C.E C.F theory (premises s) q i (q i) := by
  have he : update theory (premises s) (bits (conclusions s))=bits (conclusions s) :=
    update_least (checked s)
  apply (update_iff C theory (premises s) (bits (conclusions s)) i _).mpr
  rw [he]
  rfl

end Concise.NativeGeometricClaims
