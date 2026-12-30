import RHStepCommon
import RHStepPower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Recover a cycle with both adjoints and use it to obtain the frame. The
    diagonal weights and cubic formulas hold on determinants defined
    from this frame, with no candidate solution supplied. -/
theorem step_joint (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x)
    (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) :
    ∃ o f, Origin Q o ∧
    (∃ H i n b, Contact.Paired Q H H ∧
      H e i ∧ H i n ∧ H n b ∧ H b e ∧ ¬ Contact.Row Q e n ∧
      (∀ x y z, H x y → H y z → IntrinsicSum Q x z o) ∧
      (∀ x y u v a c, H x u → H y v → RawRead Q e u y a → RawRead Q e x v c →
        IntrinsicSum Q a c o) ∧
      (∀ x y u v r s, H x u → H u r → H y v → H v s → ∀ a,
        RawRead Q e r y a ↔ RawRead Q e x s a)) ∧
    (∃ b c m μ, IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      PlaneDet Q e o f (ChartMetric Q e o true e e) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true e e) m ∧
      ro_positive Q e o m ∧ am_mul Q e o m m μ ∧
      (∀ k, (∃ a, WeightAt Q e o (fun i j => hs_pair Q e o true e i e j) k e e a ∧
        am_mul Q e o a μ m) ↔ SameRow Q k c) ∧
      ∀ n k, IntrinsicSum Q n e k →
        ((∃ a, WeightAt Q e o (fun i j => hs_pair Q e o true e i e j) k e e a ∧
        am_mul Q e o a μ m) ↔ SameRow Q n b)) ∧
    (∀ x, (∃ a m μ, AreaCompact Q e o f x x a ∧ ro_positive Q e o a ∧
      PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧
      ro_positive Q e o m ∧ am_mul Q e o a m e ∧
      am_mul Q e o m m μ ∧ am_mul Q e o a μ m ∧
      ∀ v, am_mul Q e o a v m ↔ SameRow Q v μ) ∧
    (rball Q e o x → ∃ b, AreaPartner Q e o f x x b ∧ ro_positive Q e o b ∧
      PlaneDet Q e o f (ChartMetric Q e o false x x) b ∧
      PlaneDet Q e o f (FirstResponse Q e o false x x) b ∧
      ∀ v, am_mul Q e o b v b ↔ SameRow Q v e)) ∧
      (let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ x y a, AreaCompact Q e o f x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
      (∀ x y b, AreaPartner Q e o f x y b ↔ ∃ z t, RawRead Q e y x z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o)))) ∧
    rax_solution Q e (AreaCompact Q e o f) (AreaPartner Q e o f) ∧
    (∀ K L : X → X → X → Prop, rax_solution Q e K L →
      (∀ x y a, K x y a ↔ AreaCompact Q e o f x y a) ∧
      (∀ x y b, L x y b ↔ AreaPartner Q e o f x y b)) := by
  obtain ⟨z,H,i,n,b,blank,p,ei,hn,nb,be,ne,half,skew,self⟩ := step_operators geo fixed
  have common := step_common geo
  obtain ⟨sym,loop,whole,_,_,_,_,tr,fe,ej,jj,quiet,both,_,_,m,fy,ye⟩ := common
  obtain ⟨sep,move⟩ := early_orbit loop ⟨H,i,n,b,p,ei,hn,nb,be,ne⟩
  have tests := early_recover sym loop whole tr fe ej jj quiet both m fy ye sep move
  obtain ⟨o,f,M,D,P,w⟩ := contact_chart tests
  have zero := ra_origin w
  have zo : SameRow Q z o := fun t =>
    ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩
  obtain ⟨k,l⟩ := area_agreement w
  have run := ((raw_whole sym loop).mp whole).1
  have density := step_density w k l
  have faces := local_faces w loop run k l
  have s := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k,l⟩)
  exact ⟨o,f,zero,⟨H,i,n,b,p,ei,hn,nb,be,ne,
    fun _ _ _ a c => (ag_rows w am_refl am_refl zo).mp (half _ _ _ a c),
    fun _ _ _ _ _ _ a c r t => (ag_rows w am_refl am_refl zo).mp (skew _ _ _ _ _ _ a c r t),
    self⟩,step_power w,density,faces,s,fun _ _ other => rax_same_mark other s⟩

/-- For a fixed relation and unit the two tables are selected entry
    by entry. Their existence and the point fixed condition coincide
    on the explicit geometric background. -/
theorem step_selection (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) :
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ↔
    ∃ o f, Origin Q o ∧ rax_solution Q e (AreaCompact Q e o f) (AreaPartner Q e o f) ∧
      (∀ K L : X → X → X → Prop, rax_solution Q e K L →
      (∀ x y a, K x y a ↔ AreaCompact Q e o f x y a) ∧
      (∀ x y b, L x y b ↔ AreaPartner Q e o f x y b)) := by
  constructor
  · intro fixed
    obtain ⟨o,f,z,_,_,_,_,s,unique⟩ := step_joint geo fixed
    exact ⟨o,f,z,s,unique⟩
  rintro ⟨_,_,_,s,_⟩
  exact (step_frontier geo).mp ⟨_,_,s⟩

#print axioms step_joint
#print axioms step_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
