import NativeReturnReadings
import NativeAdmittedInputs

/-! Start with a completely arbitrary entering compact kernel. Only its
first pullback is compared to the profile. The next pullback has to
repeat the first. Test two entries of that returned kernel. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeReturnObservations
open NativeSelection NativeCompletedScalarAlgebra
open NativeAdmittedInputs (CompactEvent)
variable {m : Nat}

def probe (x : Vec m) : ChartPoint true m := ⟨x,.inl rfl⟩

def pull (u v : Vec m) (k : ChartKernel true m) : ChartKernel true m :=
  fun x y => k (probe (generator u v x.val)) (probe (generator u v y.val))

def samples (u v : Vec m) (k : ChartKernel true m) : Prop :=
  k (probe (generator u v u)) (probe u)=1 ∧
  k (probe (generator u v (generator u v u))) (probe u)=0

def Loop (u v : Vec m) (k : ChartKernel true m) : Prop :=
  pull u v k=canonical true m ∧ pull u v (pull u v k)=pull u v k ∧ samples u v (pull u v k)

theorem returns_iff (u v : Vec m) :
    pull u v (canonical true m)=canonical true m ↔ Admits true u v := by
  rw [admits_iff]
  constructor
  · intro h
    exact ⟨fun _ _ => .inl rfl,fun x y _ _ => congrFun (congrFun h (probe x)) (probe y)⟩
  · rintro ⟨_,h⟩
    exact funext fun x => funext fun y => h _ _ x.property y.property

theorem select {u v : Vec m} {k : ChartKernel true m} (h : Loop u v k) : Joint u v := by
  obtain ⟨hk,hs,ht⟩ := h
  rw [hk] at hs ht
  exact (joint_by_readings u v).mp ⟨(returns_iff _ _).mp hs,ht⟩

/-- Skewness plus isometry makes minus the generator a two-sided inverse. -/
theorem square {u v : Vec m} (h : Joint u v) (x : Vec m) :
    generator u v (generator u v x)=smul (-1) x := by
  have he := dimension_of_selected (h true)
  subst m
  have hi := global_isometry ((admits_iff _ _ _).mp (h true).2.2).2
  funext i
  have hz := generator_skew u v (generator u v x) (axis i 1)
  rw [hi,overlap_axis,overlap_axis,star_one] at hz
  unfold smul
  grind only

theorem inverse {u v : Vec m} (h : Joint u v) (x : Vec m) :
    generator u v (smul (-1) (generator u v x))=x ∧
    smul (-1) (generator u v (generator u v x))=x := by
  have he : smul (-1) (generator u v (generator u v x))=x := by
    rw [square h]
    funext i
    unfold smul
    grind only
  exact ⟨(generator_smul _ _ _ _).trans he,he⟩

theorem pull_injective {u v : Vec m} (h : Joint u v) {k l : ChartKernel true m}
    (he : pull u v k=pull u v l) : k=l := by
  have onto (x : ChartPoint true m) :
      ∃ y : ChartPoint true m, probe (generator u v y.val)=x :=
    ⟨probe (smul (-1) (generator u v x.val)),Subtype.ext (inverse h x.val).1⟩
  funext x y
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  exact congrFun (congrFun he a) b

theorem entering {u v : Vec m} {k : ChartKernel true m} (h : Loop u v k) :
    k=canonical true m := by
  exact (pull_injective (select h) h.2.1.symm).trans h.1

theorem loop_iff (u v : Vec m) (k : ChartKernel true m) :
    Loop u v k ↔ Joint u v ∧ k=canonical true m := by
  constructor
  · exact fun h => ⟨select h,entering h⟩
  · rintro ⟨h,rfl⟩
    have ht := (joint_by_readings _ _).mpr h
    have he := (returns_iff _ _).mpr ht.1
    refine ⟨he,?_,?_⟩
    · rw [he,he]
    · rw [he]
      exact ht.2

theorem exists_loop (u v : Vec m) : (∃ k, Loop u v k) ↔ Joint u v :=
  ⟨fun ⟨_,h⟩ => select h,fun h => ⟨_,(loop_iff u v _).mpr ⟨h,rfl⟩⟩⟩

theorem dimension_iff (m : Nat) : (∃ (u v : Vec m) (k : ChartKernel true m), Loop u v k) ↔ m=2 := by
  simp only [exists_loop,joint_iff_two]

/-- Build a compact chart transition with exactly the entering kernel,
without any initial admission predicate, extra state or prior witness. -/
def transition {u v : Vec m} {k : ChartKernel true m} (h : Loop u v k) : CompactEvent m :=
  let step : Event true u v (fun _ : Unit => k) id () () :=
    ⟨fun _ _ => .inl rfl,Prod.ext h.1 rfl⟩
  let D : Domain true u v (fun _ : Unit => k) (fun _ => True) id := {
    admitted := fun _ => True
    defined := fun _ _ _ _ => .inl rfl
    carries := fun _ _ => ⟨entering h,trivial⟩
    prior := fun _ _ => ⟨(),trivial,step⟩ }
  ⟨u,v,(select h true).1,(select h true).2.1,Unit,_,_,_,D,(),(),trivial,trivial,step⟩

theorem of_transition (w : CompactEvent m) : Loop w.u w.v (w.K w.source) :=
  (loop_iff _ _ _).mpr ⟨NativeAdmittedInputs.both_faces w,(w.D.carries w.source w.before).1⟩

end Concise.NativeReturnObservations
