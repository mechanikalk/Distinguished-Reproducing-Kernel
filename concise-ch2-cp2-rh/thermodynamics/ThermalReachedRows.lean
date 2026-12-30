import ThermalRetentionAdd

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- All labels seen at some recovered count from the blank. -/
def ReachedRows (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (z : X) : Prop :=
  ∃ n V', RetentionAfter Q e o K L (SameRow Q o) n V' ∧ V' z

theorem thermal_retention_keep {U' V' : X → Prop}
    (run : RetentionAfter Q e o K L U' n V') : ∀ z, U' z → V' z :=
  run (fun _ Y' => ∀ z, U' z → Y' z) (fun _ _ _ hit => hit)
    (fun _ _ _ keep _ z hit => .inl (keep z hit))

theorem thermal_retention_step {U' V' : X → Prop}
    (run : RetentionAfter Q e o K L U' n V') (nj : IntrinsicSum Q n e j) :
    RetentionAfter Q e o K L U' j (RetainedRows Q e o K L V') :=
  fun F start next => next n j V' (run F start next) nj

/-- Bring two observations to one collection by adding their counts
    in the two possible orders. -/
theorem thermal_reached_together (w : rw_marked Q e o f M D P)
    (hx : ReachedRows Q e o K L x) (hy : ReachedRows Q e o K L y) :
    ∃ n V', RetentionAfter Q e o K L (SameRow Q o) n V' ∧ V' x ∧ V' y := by
  obtain ⟨a,U',first,sx⟩ := hx
  obtain ⟨b,W',last,sy⟩ := hy
  obtain ⟨n,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨V',right⟩ := thermal_retention_exists K L U' (thermal_retention_count last)
  obtain ⟨Y',left⟩ := thermal_retention_exists K L W' (thermal_retention_count first)
  have here := thermal_retention_add w first right n ab
  have there := thermal_retention_add w last left n (an_swap w ab)
  exact ⟨n,V',here,thermal_retention_keep right x sx,
    (thermal_retention_unique w here n Y' there am_refl y).mpr (thermal_retention_keep left y sy)⟩

/-- Once all reached rows are included, another complete evaluation
    of both tables adds no label. -/
theorem thermal_reached_fixed (w : rw_marked Q e o f M D P) (K L : X → X → X → Prop) :
    (∀ z, SameRow Q o z → ReachedRows Q e o K L z) ∧
    ∀ z, RetainedRows Q e o K L (ReachedRows Q e o K L) z ↔ ReachedRows Q e o K L z := by
  refine ⟨fun _ oz => ⟨o,SameRow Q o,fun _ start _ => start o am_refl,oz⟩,?_⟩
  intro z
  refine ⟨?_,fun hit => .inl hit⟩
  rintro (hit|⟨x,y,hx,hy,kz⟩|⟨u,v,⟨bu,x,i,hx,xi,ui⟩,⟨bv,y,j,hy,yj,vj⟩,lz⟩)
  · exact hit
  · obtain ⟨n,V',run,sx,sy⟩ := thermal_reached_together w hx hy
    obtain ⟨m,nm⟩ := (an_group w).reversible.toProbeSum.total n e
    exact ⟨m,_,thermal_retention_step run nm,.inr (.inl ⟨x,y,sx,sy,kz⟩)⟩
  obtain ⟨n,V',run,sx,sy⟩ := thermal_reached_together w hx hy
  obtain ⟨m,nm⟩ := (an_group w).reversible.toProbeSum.total n e
  exact ⟨m,_,thermal_retention_step run nm,.inr (.inr
    ⟨u,v,⟨bu,x,i,sx,xi,ui⟩,⟨bv,y,j,sy,yj,vj⟩,lz⟩)⟩

/-- Any closed collection containing the blank rows contains all
    the reached rows. -/
theorem thermal_reached_least {U' : X → Prop} (start : ∀ z, SameRow Q o z → U' z)
    (step : ∀ z, RetainedRows Q e o K L U' z → U' z) :
    ∀ z, ReachedRows Q e o K L z → U' z := by
  rintro z ⟨n,V',run,hit⟩
  suffices keep : ∀ a, V' a → U' a from keep z hit
  refine run (fun _ Y' => ∀ a, Y' a → U' a) (fun _ _ => start) ?_
  rintro _ _ _ keep _ a (ha|⟨x,y,hx,hy,ka⟩|⟨u,v,⟨bu,x,i,hx,xi,ui⟩,⟨bv,y,j,hy,yj,vj⟩,la⟩)
  · exact keep a ha
  · exact step a (.inr (.inl ⟨x,y,keep x hx,keep y hy,ka⟩))
  exact step a (.inr (.inr ⟨u,v,⟨bu,x,i,keep x hx,xi,ui⟩,⟨bv,y,j,keep y hy,yj,vj⟩,la⟩))

#print axioms ReachedRows
#print axioms thermal_retention_keep
#print axioms thermal_retention_step
#print axioms thermal_reached_together
#print axioms thermal_reached_fixed
#print axioms thermal_reached_least
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
