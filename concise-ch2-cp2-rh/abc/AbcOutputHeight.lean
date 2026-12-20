import AbcOutputEntry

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

variable {A B E R T Y : X}

/-- Supply all the factors before making either comparison.
    The power of c remains the actual observation. -/
theorem abc_output_height (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (cz : AbcRepeatLeg Q e o c z)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o) (jr : am_mul Q e o j r t)
    (kl : IntrinsicSum Q k e l) (tl : rpow_at Q e o t l u) (ck : rpow_at Q e o c k v)
    (zl : rpow_at Q e o z l h) :
    (∃ A B E T R x y g, AbcRadical Q e o a A ∧ AbcRadical Q e o b B ∧
      AbcRadical Q e o c E ∧ am_mul Q e o E z c ∧ am_mul Q e o A B T ∧
      am_mul Q e o T E r ∧ am_mul Q e o j T R ∧ rpow_at Q e o R l x ∧
      rpow_at Q e o z k y ∧ am_mul Q e o x E g ∧
      (Smaller Q e o u v ↔ Smaller Q e o g y)) ∧
    (Smaller Q e o u v → Smaller Q e o c h) := by
  obtain ⟨hc,nc,_,_,_,nr,_⟩ := abc_positive w point
  obtain ⟨hz,E,rc,Ez⟩ := cz
  have nE : ¬ SameRow Q E o := fun eo => nc ((am_zero w Ez).mpr (.inl eo))
  have nz : ¬ SameRow Q z o := fun zo => nc ((am_zero w Ez).mpr (.inr zo))
  obtain ⟨A,ra⟩ := abc_radical_exists w point.1 point.2.2.1
  obtain ⟨B,rb⟩ := abc_radical_exists w point.2.1 point.2.2.2.1
  obtain ⟨T,AB,TE⟩ := abc_split_radical w point ra rb rc
  have nT : ¬ SameRow Q T o := fun To => nr ((am_zero w TE).mpr (.inl To))
  obtain ⟨R,hR,jT⟩ := cd_mul w hj (count_mul w ra.1 rb.1 AB)
  obtain ⟨x,Rl,hx,nx,_⟩ := abc_power w hR (aq_live w jT nj nT) (rpow_count tl)
  obtain ⟨y,zk,hy,_⟩ := abc_power w hz nz (rpow_count ck)
  obtain ⟨g,_,xE⟩ := cd_mul w hx rc.1
  have test := abc_output_cancel w hR rc.1 nE hz (am_compose w jT TE jr) Ez kl tl ck Rl zk xE
  refine ⟨⟨A,B,E,T,R,x,y,g,ra,rb,rc,Ez,AB,TE,jT,Rl,zk,xE,test⟩,?_⟩
  intro ex
  have Eg := divisor_within w rc.1 (aq_live w xE nx nE)
    ⟨x,hx,aq_comm w xE (cd_axis w rc.1)⟩
  have Ey := (abc_order w hy rc.1).resolve_left
    (fun yE => read_no_back w (test.mp ex) (within_trans w yE Eg))
  exact (abc_dilate w rc.1 hy hz nz (aq_comm w Ez (cd_axis w hz))
    ((rpow_step w zk kl).mp zl)).mp Ey

/-- Only the factor left in the height after removing its distinct
    primes is tested here. A common bound remains to be supplied. -/
def AbcOutputTail (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ Y, rc_count Q e o Y ∧ (¬ SameRow Q Y o) ∧
      ∀ a b c n r z l u v, AbcPoint Q e o a b c n r → AbcRepeatLeg Q e o c z →
        IntrinsicSum Q k e l → rpow_at Q e o r l u → rpow_at Q e o c k v →
        Smaller Q e o u v → Within Q e o z Y

theorem abc_output_tail (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcOutputTail Q e o := by
  constructor
  · intro uniform k hk nk
    obtain ⟨Y,hY,nY,all⟩ := abc_uniform_tail w uniform k hk nk
    refine ⟨Y,hY,nY,?_⟩
    intro a b c n r z l u v point cz kl rl ck ex
    have zc := divisor_within w cz.1 (abc_positive w point).2.1 (abc_repeat_leg_dvd w cz)
    exact within_trans w zc (all a b c n r l v u point kl ck rl ex)
  intro bound
  apply abc_tail_uniform w
  intro k hk nk
  obtain ⟨Y,hY,nY,all⟩ := bound k hk nk
  obtain ⟨L,kL⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨H,YL,hH,nH,_⟩ := abc_power w hY nY (rc_succ hk kL)
  refine ⟨H,hH,nH,?_⟩
  intro a b c n r l v u point kl ck rl ex
  obtain ⟨_,_,z,_,_,cz⟩ := abc_repeat_legs w point
  have zY := all a b c n r z l u v point cz kl rl ck ex
  obtain ⟨h,_,zl,_⟩ := rpow_total w (cd_axis w cz.1) (rpow_count rl)
  have Yl := rpow_move w YL am_refl ((an_group w).single kL kl) am_refl
  obtain ⟨g,hg,_,cg⟩ := (abc_output_height w point cz (count_one w) (am_one_live w)
    am_one_left kl rl ck zl).2 ex
  exact within_trans w ⟨g,hg,cg⟩ (abc_power_mono w cz.1 hY zY zl Yl)

#print axioms abc_output_height
#print axioms AbcOutputTail
#print axioms abc_output_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
