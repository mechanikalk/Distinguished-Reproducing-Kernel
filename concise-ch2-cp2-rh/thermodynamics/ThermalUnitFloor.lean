import ThermalCensusReturn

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

/-- Two half-open unit intervals with count endpoints can meet
    only when their lower endpoints agree as rows. -/
theorem thermal_floor_unique (w : rw_marked Q e o f M D P)
    (ci : rc_count Q e o i) (ck : rc_count Q e o k)
    (ij : IntrinsicSum Q i e j) (kl : IntrinsicSum Q k e l)
    (ix : RadialLe Q e o i x) (xj : ro_less Q e o x j)
    (kx : RadialLe Q e o k x) (xl : ro_less Q e o x l) : SameRow Q k i := by
  rcases ro_total w (rc_self w ck) (rc_self w ci) with same|ki|ik
  · exact same
  · obtain ⟨u,cu,nu,ku⟩ := (roc_gap w ck ci).mp ki
    obtain ⟨v,cv,ve⟩ := (rc_cases cu).resolve_left nu
    have vl := az_rotate w ve (an_swap w kl) (an_swap w ku)
    have li : RadialLe Q e o l i := ⟨v,roc_nonnegative w cv,an_swap w vl⟩
    exact False.elim (ro_strict w (thermal_le_lt w li (thermal_le_lt w ix xl)) am_refl)
  obtain ⟨u,cu,nu,iu⟩ := (roc_gap w ci ck).mp ik
  obtain ⟨v,cv,ve⟩ := (rc_cases cu).resolve_left nu
  have vj := az_rotate w ve (an_swap w ij) (an_swap w iu)
  have jk : RadialLe Q e o j k := ⟨v,roc_nonnegative w cv,an_swap w vj⟩
  exact False.elim (ro_strict w (thermal_le_lt w jk (thermal_le_lt w kx xj)) am_refl)

/-- A count bound suffices to locate any nonnegative reading in its
    unique unit interval. No global cofinality of counts is used. -/
theorem thermal_unit_floor (w : rw_marked Q e o f M D P)
    (ch : rc_count Q e o h) (nx : ro_real_square Q e o x) (xh : ro_less Q e o x h) :
    ∃ i j, rc_count Q e o i ∧ ro_less Q e o i h ∧ IntrinsicSum Q i e j ∧
      RadialLe Q e o i x ∧ ro_less Q e o x j ∧
      ∀ k l, rc_count Q e o k → IntrinsicSum Q k e l → RadialLe Q e o k x →
        ro_less Q e o x l → SameRow Q k i := by
  have cell : ∃ i j, rc_count Q e o i ∧ IntrinsicSum Q i e j ∧
      RadialLe Q e o i x ∧ ro_less Q e o x j := by
    refine rc_induct ch (fun u => ro_less Q e o x u →
      ∃ i j, rc_count Q e o i ∧ IntrinsicSum Q i e j ∧
        RadialLe Q e o i x ∧ ro_less Q e o x j) ?_ ?_ xh
    · intro u uo xu
      have ux : RadialLe Q e o u x :=
        ⟨x,nx,an_swap w ((rc_add_zero w uo).mpr am_refl)⟩
      exact False.elim (ro_strict w (thermal_le_lt w ux xu) am_refl)
    intro i j ci prev ij xj
    rcases ro_total w (rc_self w ci) (ro_self w nx) with same|ix|xi
    · exact ⟨i,j,ci,ij,thermal_le_same w same,xj⟩
    · obtain ⟨d,pd,id⟩ := ix
      exact ⟨i,j,ci,ij,⟨d,pd.1,id⟩,xj⟩
    exact prev xi
  obtain ⟨i,j,ci,ij,ix,xj⟩ := cell
  exact ⟨i,j,ci,thermal_le_lt w ix xh,ij,ix,xj,
    fun _ _ ck kl => thermal_floor_unique w ci ck ij kl ix xj⟩

#print axioms thermal_floor_unique
#print axioms thermal_unit_floor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
