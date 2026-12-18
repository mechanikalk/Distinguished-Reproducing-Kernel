import RHWindowSolution
import RHZetaReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- Record the diagonal comparison and the band calculation on
    the same selected tables. Neither is a premise of the other. -/
theorem window_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ K L, rax_solution Q e K L ∧
    let result := ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ∧
      AxisReadings Q e K ∧ WindowConclusions Q e K L ∧ (∀ Z, Z ↔ hs_member K L Z) ∧
      ∀ F : X → X → X → Prop, F = K ∨ F = L →
        let R := ContactLevel (Links F)
        Equivalent Q R ∧ R e e ∧ rax_solution R e K L ∧
          AxisReadings R e K ∧ WindowConclusions R e K L ∧
          hs_member K L (AxisReadings R e K ∧ WindowConclusions R e K L)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := zeta_return given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨K,L,pair,⟨back,axis,record,both⟩,_⟩ := all e ee
  refine ⟨K,L,pair,?_⟩
  intro result
  suffices out : result from ⟨out,(record _).mp out⟩
  refine ⟨back,axis,window_solution pair,record,?_⟩
  intro F side R
  obtain ⟨same,loop,again,read,_⟩ := both F side
  have wins := window_solution again
  exact ⟨same,loop,again,read,wins,(record _).mp ⟨read,wins⟩⟩

/-- In a constructed solution the two kinds of limits agree with
    the geometric test throughout the range ending at (√5+1)². -/
theorem window_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
    Q e e ∧ rax_solution Q e K L ∧ AxisReadings Q e K ∧ WindowConclusions Q e K L ∧
    ∃ o, Origin Q o ∧
    let result :=
      (∃ i, Turn Q e o i) ∧ ∀ i, Turn Q e o i →
      let S := Gaussian Q e o i
      ∃ α β γ μ, RadiusScale Q e o α β γ μ ∧
      ∃ p q ν b y H, IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧
      NormAt Q e o p μ ∧ IntrinsicSum Q μ i q ∧ PrimeEquation Q e o i q ∧
      NormAt Q e o q ν ∧ (∃ t, IntrinsicSum Q μ μ t ∧ IntrinsicSum Q t e ν) ∧
      ro_positive Q e o b ∧ am_mul Q e o b b ν ∧ IntrinsicSum Q b e y ∧ am_mul Q e o y y H ∧
      ∀ s a d m, Aligned Q e s → IntrinsicSum Q s a e → IntrinsicSum Q a d s →
        NormAt Q e o d m → WindowLe Q e o m H →
        (TraceApproach Q e o S K L s ↔ (Critical Q e o s ∧ WindowLe Q e o γ m)) ∧
        (TraceDecay Q e o S K L s ↔ (Critical Q e o s ∧ WindowLe Q e o γ m)) ∧
        ((PrimeBand Q e o μ s ∨ PrimeBand Q e o ν s) ↔ (Critical Q e o s ∧ WindowLe Q e o γ m)) ∧
      ((∃ r n, PrimeEquation Q e o i r ∧ NormAt Q e o r n ∧ PrimeBand Q e o n s) ↔
        (Critical Q e o s ∧ WindowLe Q e o γ m))
    result ∧ hs_member K L result := by
  obtain ⟨X,Q,e,_,_,ee,sol,cover⟩ := approach_witness
  obtain ⟨K,L,pair,⟨_,axis,win,record,_⟩,_⟩ := (window_return (polar_recover sol ee)).2 e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp pair)
  refine ⟨X,Q,e,K,L,ee,pair,axis,win,o,ra_origin w,?_⟩
  intro result
  suffices out : result from ⟨out,(record _).mp out⟩
  refine ⟨turn_exists w,?_⟩
  intro i hi S
  have eq : ∀ x, S x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  obtain ⟨α,β,γ,μ,scale⟩ := radius_scale w
  obtain ⟨p,q,ν,b,y,H,ei,hp,pn,mi,hq,qn,five,pb,bb,by',yy,overlap⟩ := window_overlap w hi scale
  refine ⟨α,β,γ,μ,scale,p,q,ν,b,y,H,ei,hp,pn,mi,hq,qn,five,pb,bb,by',yy,?_⟩
  intro s a d m rs sa ad dn up
  obtain ⟨both,any⟩ := overlap s a d m sa ad dn up
  have sufficient : (Critical Q e o s ∧ WindowLe Q e o γ m) →
      TraceApproach Q e o S K L s ∧ TraceDecay Q e o S K L s := by
    intro target
    obtain ⟨_,_,hr,rn,band⟩ := any.mpr target
    exact approach_every w hi eq k' l' (cover o (ra_origin w)) hr rn band
  have necessary : TraceDecay Q e o S K L s → (Critical Q e o s ∧ WindowLe Q e o γ m) := by
    intro decay
    obtain ⟨line,_,bound⟩ := radius_critical w hi eq k' l' scale rs decay
    exact ⟨line,bound a d m sa ad dn⟩
  exact ⟨⟨fun h => necessary (gap_approach w hi eq k' l' rs h),fun h => (sufficient h).1⟩,
    ⟨necessary,fun h => (sufficient h).2⟩,both,any⟩

#print axioms window_return
#print axioms window_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
