import ThermalTrialUnique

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

/-- Substitution of trial constants requires only equality of rows. -/
theorem thermal_trial_move (w : rw_marked Q e o f M D P)
    (test : UpperTest Q e o K L a b G W Z U) (yz : SameRow Q Y Z) (bu : SameRow Q B U) :
    UpperTest Q e o K L a b G W Y B := by
  intro x y q R S V H T E C J v a' b' A F m nx step row ve raw loss va
  obtain ⟨r,s,i,ry,sb,sf,af,ri⟩ := loss
  exact test x y q R S V H T E C J v a' b' A F m nx step row ve raw
    ⟨r,s,i,am_move w ry am_refl yz am_refl,am_move w sb am_refl bu am_refl,
      (ag_rows w am_refl am_refl bu).mp sf,af,(ag_rows w am_refl am_refl yz).mp ri⟩ va

/-- Produce the measured totals and compare them to arbitrary
    trial totals on the very same family of raw intervals. -/
theorem thermal_upper_selection (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a) :
    ∃ Z U N G W, ModeReading Q e o K L a b Z U N ∧
      (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
        am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
      ro_positive Q e o Z ∧ ro_positive Q e o U ∧ UpperTest Q e o K L a b G W Z U ∧
      ∀ Y B, UpperTest Q e o K L a b G W Y B ↔ SameRow Q Y Z ∧ SameRow Q B U := by
  obtain ⟨r,s,n,j,m,i,k,l,two,three,bb,nn,jn,sa,_,_,pn,_,_,_,_,_,mk,jl,kn,pos,_⟩ :=
    thermal_rates w ca cb nb
  have pk := pos.mpr (ro_lt_rows w low ((an_group w).single bd bb) am_refl)
  obtain ⟨Z,U,N,read,pz,pu,_,ky,lb,_⟩ :=
    thermal_modes w k' l' ca cb nb two three bb nn jn sa mk jl kn pn pk
  obtain ⟨r',s',_,_,_,_,_,g,G,W,two',three',_,_,_,_,_,_,_,_,_,ew,sg',rg',_⟩ :=
    thermal_raw_pair w k' l'
  have rr := (an_group w).single two' two
  have ss := (an_group w).single ((ag_rows w rr am_refl am_refl).mp three') three
  have sg := am_move w sg' ss am_refl am_refl
  have rg := am_move w rg' rr am_refl am_refl
  have test : UpperTest Q e o K L a b G W Z U := by
    intro x y q R S V H T E C J v a' b' A F m' nx step row ve raw loss va
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,row',_,_,_,ve',_,_,raw',loss',va',_,sx,xa,_⟩ :=
      thermal_shell_increments w k' l' two three bb nn jn sa mk jl kn pn pk ew sg rg ky lb nx step
    exact thermal_upper_transfer w k' l' row' row ve' ve raw' raw loss' loss va' va sx xa
  exact ⟨Z,U,N,G,W,read,⟨r,s,g,two,three,ew,sg,rg⟩,pz,pu,test,fun _ _ =>
    ⟨thermal_trial_unique w k' l' ca cb nb bd low two three ew sg rg pz pu test,
      fun h => thermal_trial_move w test h.1 h.2⟩⟩

#print axioms thermal_trial_move
#print axioms thermal_upper_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
