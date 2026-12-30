import AbcFirstInput

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Search through a common multiple. The generator must be positive,
    even if all heights through the cutoff fail the selection test. -/
theorem abc_first_least (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hh : rc_count Q e o h) :
    ∃ x, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ AbcFirstPass Q e o k h x ∧
      ∀ y, rc_count Q e o y → (¬ SameRow Q y o) → Smaller Q e o y x →
        ¬ AbcFirstPass Q e o k h y := by
  let First := ∃ x, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ AbcFirstPass Q e o k h x ∧
    ∀ y, rc_count Q e o y → (¬ SameRow Q y o) → Smaller Q e o y x →
      ¬ AbcFirstPass Q e o k h y
  let Empty := fun b => ∀ y, rc_count Q e o y → Within Q e o y b →
    (¬ SameRow Q y o) → ¬ AbcFirstPass Q e o k h y
  obtain ⟨t,ht,nt,cover⟩ := count_common_multiple w hh
  have scan : First ∨ Empty t := by
    refine rc_induct ht (fun b => First ∨ Empty b) ?_ ?_
    · intro b bo
      right
      rintro y hy ⟨v,hv,yv⟩ ny _
      exact ny (ro_proper w (roc_nonnegative w hy) (roc_nonnegative w hv)
        ((ag_rows w am_refl am_refl bo).mp yv)).1
    intro a b ha prev ab
    rcases prev with yes|none
    · exact .inl yes
    have hb := rc_succ ha ab
    rcases abc_first_decide w hk hh hb with good|bad
    · exact .inl ⟨b,hb,roc_live w ha ab,good,
        fun y hy ny yb => none y hy (abc_radix_previous w ab yb) ny⟩
    right
    intro y hy yb ny pass
    rcases abc_order w hb hy with by'|lt
    · have eq := count_bound_antisymm w yb by'
      obtain ⟨u,yy,all⟩ := pass
      exact bad ⟨u,am_move w yy eq eq am_refl,all⟩
    exact none y hy (abc_radix_previous w ab lt) ny pass
  refine scan.resolve_right ?_
  intro none
  obtain ⟨u,_,tt⟩ := cd_mul w ht ht
  refine none t ht (abc_within_self w t) nt ⟨u,tt,?_⟩
  intro c hc ch pick
  obtain ⟨a,b,_,_,_,_,_,ha,hb,na,_,sum,_⟩ := pick
  exact cd_trans w (cover c hc (abc_add_live w ha hb na sum) ch) ⟨t,ht,tt⟩

/-- The gcd still passes, since taking squares preserves the gcd.
    Minimality forces the gcd to be the original input. -/
theorem abc_first_exists (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hh : rc_count Q e o h) :
    ∃ x, AbcFirstInput Q e o k h x := by
  obtain ⟨x,hx,nx,⟨a,xx,all⟩,least⟩ := abc_first_least w hk hh
  refine ⟨x,hx,nx,?_⟩
  intro y hy
  constructor
  · rintro ⟨b,yy,other⟩
    rcases hs_row_cases w y o with yo|ny
    · exact cd_zero w hx yo
    obtain ⟨g,gcd⟩ := count_gcd w hx hy
    have ng : ¬ SameRow Q g o := by
      obtain ⟨_,_,gu⟩ := gcd.2.1
      exact fun go => nx ((am_zero w gu).mpr (.inl go))
    obtain ⟨t,_,gg⟩ := cd_mul w gcd.1 gcd.1
    have sq := abc_first_gcd w hx nx hy ny gcd xx yy gg
    have pass : AbcFirstPass Q e o k h g := ⟨t,gg,fun c hc ch sel =>
      count_greatest w sq hc (all c hc ch sel) (other c hc ch sel)⟩
    have xg := (abc_order w hx gcd.1).resolve_right (fun gx => least g gcd.1 ng gx pass)
    have eq := count_bound_antisymm w (divisor_within w gcd.1 nx gcd.2.1) xg
    exact cd_move w gcd.2.2.1 eq am_refl
  intro xy
  obtain ⟨b,_,yy⟩ := cd_mul w hy hy
  exact ⟨b,yy,fun c hc ch sel => cd_trans w (all c hc ch sel) (abc_dvd_product w xy xy xx yy)⟩

theorem abc_first_mono (w : rw_marked Q e o f M D P)
    (left : AbcFirstInput Q e o k h x) (right : AbcFirstInput Q e o k j y)
    (hj : Within Q e o h j) : CountDvd Q e o x y := by
  obtain ⟨b,yy,all⟩ := (right.2.2 y right.1).mpr (cd_self w right.1)
  exact (left.2.2 y right.1).mp ⟨b,yy,fun c hc ch => all c hc (within_trans w ch hj)⟩

theorem abc_first_unique (w : rw_marked Q e o f M D P)
    (left : AbcFirstInput Q e o k h x) (right : AbcFirstInput Q e o k h y) :
    SameRow Q x y :=
  cd_antisymm w (abc_first_mono w left right (abc_within_self w h))
    (abc_first_mono w right left (abc_within_self w h))

#print axioms abc_first_least
#print axioms abc_first_exists
#print axioms abc_first_mono
#print axioms abc_first_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
