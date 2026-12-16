namespace Concise.EqualityTest
open LogicalStrength Tagged HelperLogic
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Screen Extraction
universe u v w
variable {X : Type} {K : X → X → X → Prop} {e f o : X}


theorem sorts (h : fixed.{max v w}) : pointwise.{v,w} := by
  have e : pointwise.{max v w + 1,max v w + 1} := fixed_exact.mp h
  intro A B f g eq
  let D := ULift.{w} (PLift A)
  let T (i : D) := ULift.{v} (PLift (B i.down.down))
  let wrap (k : ∀ a, B a) : ∀ i, T i := fun i => ⟨⟨k i.down.down⟩⟩
  let read (k : ∀ i, T i) (a : A) := (k ⟨⟨a⟩⟩).down.down
  have q : wrap f = wrap g := e fun i =>
    congrArg (fun x : B i.down.down => (⟨⟨x⟩⟩ : T i)) (eq _)
  exact congrArg read q

theorem lowerTypes (h : fixed.{max v w}) : pointwise.{v+1,w+1} := by
  have e : pointwise.{max v w + 1,max v w + 1} := fixed_exact.mp h
  intro A B f g eq
  let D := ULift.{w} A
  let T (i : D) := ULift.{v} (B i.down)
  let wrap (k : ∀ a, B a) : ∀ i, T i := fun i => ⟨k i.down⟩
  let read (k : ∀ i, T i) (a : A) := (k ⟨a⟩).down
  have q : wrap f = wrap g := e fun i =>
    congrArg (fun x : B i.down => (⟨x⟩ : T i)) (eq _)
  exact congrArg read q

theorem historical_fixed (h : historical.{u,v+1,v+1}) : fixed.{v} :=
  fixed_exact.mpr (compression_lower (compression.mp h)).2.1

theorem historical_sorts (h : historical.{u,max v w + 1,max v w + 1}) :
    pointwise.{v,w} := sorts (historical_fixed h)

theorem historical_types (h : historical.{u,max v w + 1,max v w + 1}) :
    pointwise.{v+1,w+1} := lowerTypes (historical_fixed h)

theorem lower_small (h : fixed.{u}) : fixed.{0} := by
  intro A f e
  have eq := @h (ULift.{u} A) (fun i => ⟨f i.down⟩) (fun i => congrArg ULift.up (e i.down))
  exact congrArg (fun t : ULift.{u} A → ULift.{u} A => fun a => (t ⟨a⟩).down) eq

theorem mixed (h : fixed.{u}) :
    pointwise.{0,1} ∧ pointwise.{1,1} ∧ pointwise.{1,u+1} ∧
      pointwise.{u+1,1} ∧ pointwise.{u+1,u+1} :=
  ⟨lower_domain (lowerTypes.{0,u} h),fixed_exact.mp (lower_small h),
    lowerTypes.{0,u} h,lowerTypes.{u,0} h,fixed_exact.mp h⟩

end Concise.EqualityTest
