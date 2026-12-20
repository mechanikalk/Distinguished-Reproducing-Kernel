import AbcCeilingMass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d : X}

/-- At exponent 2d the single point 1 + 1 = 2 supplies every label
    from one through Y^d. Indeed 4^d < Y^d when Y exceeds four,
    so multiplying the two sides by Y^d gives the strict cutoff. -/
theorem abc_ceiling_obstruction (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ F T k, IntrinsicSum Q e e F ∧ am_mul Q e o F F T ∧ IntrinsicSum Q d d k ∧
      rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ AbcPoint Q e o e e F F F ∧
      ∀ Y U W, rc_count Q e o Y → Smaller Q e o T Y → rpow_at Q e o Y d U →
        AbcAtMost Q e o W (AbcCeilingMass Q e o k Y) → Within Q e o U W := by
  obtain ⟨F,two,point,_⟩ := abc_small_example w
  have hF := rc_succ (count_one w) two
  have nF := roc_live w (count_one w) two
  obtain ⟨T,hT,FF⟩ := cd_mul w hF hF
  have nT := aq_live w FF nF nF
  obtain ⟨k,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  have Fd := (ri_double w two).mpr dd
  obtain ⟨y,Ty,hy,_⟩ := abc_power w hT nT hd
  have Fy := abc_power_iterate w (rpow_succ (rpow_one w (cd_axis w hF)) two FF) Ty Fd
  refine ⟨F,T,k,two,FF,dd,count_add w hd hd dd,aq_live w Fd nF nd,point,?_⟩
  intro Y U W hY TY YU cap
  have nY : ¬ SameRow Q Y o := fun Yo =>
    read_no_back w TY ⟨T,hT,an_swap w ((rc_add_zero w Yo).mpr am_refl)⟩
  have hU := abc_power_count w hY YU
  have nU := abc_power_live w hY nY YU
  have yU := abc_power_strict w hT nT hY nY TY nd Ty YU
  obtain ⟨x,hx,UU⟩ := cd_mul w hU hU
  obtain ⟨v,_,Uy⟩ := cd_mul w hU hy
  have vx := (abc_dilate w hy hU hU nU Uy UU).mp yU
  obtain ⟨g,hg,_,Tg⟩ := TY
  have FY := within_trans w (count_square_bound w hF FF) ⟨g,hg,Tg⟩
  refine cap U (fun i _ _ j => IntrinsicSum Q i e j) hU ?_ ?_
  · rintro i hi ⟨b,hb,nb,ib⟩
    obtain ⟨a,ha,ae⟩ := (rc_cases hb).resolve_left nb
    obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
    have hj := rc_succ hi ij
    have jU : Within Q e o j U :=
      ⟨a,ha,an_swap w (az_rotate w ae (an_swap w ij) (an_swap w ib))⟩
    obtain ⟨z,hz,jy⟩ := cd_mul w hj hy
    have zv := abc_mul_mono w hj hy jU (abc_within_self w y) jy Uy
    have zx := (abc_order w hx hz).resolve_left
      (fun xz => read_no_back w vx (within_trans w xz zv))
    exact ⟨e,e,j,ij,hj,roc_live w hi ij,F,F,F,x,y,z,point,FY,rpow_add w YU YU dd UU,Fy,jy,zx⟩
  exact fun _ _ _ _ _ _ _ _ ij ab _ _ jb => rc_injective w ij ab jb

def AbcCeilingObstruction (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ d, rc_count Q e o d → (¬ SameRow Q d o) →
    ∃ F T k, IntrinsicSum Q e e F ∧ am_mul Q e o F F T ∧ IntrinsicSum Q d d k ∧
      rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ AbcPoint Q e o e e F F F ∧
      ∀ Y U W, rc_count Q e o Y → Smaller Q e o T Y → rpow_at Q e o Y d U →
        AbcAtMost Q e o W (AbcCeilingMass Q e o k Y) → Within Q e o U W

theorem abc_ceiling_obstruction_laws (w : rw_marked Q e o f M D P) :
    AbcCeilingObstruction Q e o :=
  fun _ => abc_ceiling_obstruction w

#print axioms abc_ceiling_obstruction
#print axioms AbcCeilingObstruction
#print axioms abc_ceiling_obstruction_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
