import AbcSmooth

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

/-- Select a multiple of r so that the power of its predecessor
    is strictly below x, while its own power reaches x. -/
theorem abc_smooth_round (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hx : rc_count Q e o x) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (rl : rpow_at Q e o r l y) (yx : Smaller Q e o y x) :
    ∃ s z p u, rc_count Q e o s ∧ (¬ SameRow Q s o) ∧ CountDvd Q e o r s ∧
      rc_count Q e o p ∧ IntrinsicSum Q p r s ∧ rpow_at Q e o p l u ∧
      rpow_at Q e o s l z ∧ Smaller Q e o u x ∧ Within Q e o x z := by
  have nx : ¬ SameRow Q x o := by
    obtain ⟨g,hg,_,yg⟩ := yx
    exact abc_add_live w (abc_power_count w hr rl) hg (abc_power_live w hr nr rl) yg
  obtain ⟨S,hS,rx⟩ := cd_mul w hr hx
  have nS := aq_live w rx nr nx
  obtain ⟨Z,SZ,_⟩ := abc_power w hS nS hl
  have xS := divisor_within w hx nS ⟨r,hr,aq_comm w rx (cd_axis w hx)⟩
  have xZ := within_trans w xS (abc_radix_bound w nl hS nS SZ)
  refine row_count_descent w (fun b => ∀ s z, am_mul Q e o r b s →
    rpow_at Q e o s l z → Within Q e o x z →
    ∃ s z p u, rc_count Q e o s ∧ (¬ SameRow Q s o) ∧ CountDvd Q e o r s ∧
      rc_count Q e o p ∧ IntrinsicSum Q p r s ∧ rpow_at Q e o p l u ∧
      rpow_at Q e o s l z ∧ Smaller Q e o u x ∧ Within Q e o x z)
    ?_ hx S Z rx SZ xZ
  intro b hb ih s z rb sz xz
  have hs := count_mul w hr hb rb
  have eb := (abc_order w hb (count_one w)).resolve_left fun be =>
    read_no_back w yx (within_trans w xz (abc_power_mono w hs hr
      (abc_mul_mono w hr (count_one w) (abc_within_self w r) be rb
        (am_one_right w (cd_axis w hr))) sz rl))
  obtain ⟨a,ha,na,ea⟩ := eb
  have ab := an_swap w ea
  obtain ⟨p,hp,ra⟩ := cd_mul w hr ha
  have np := aq_live w ra nr na
  obtain ⟨u,pu,hu,_⟩ := abc_power w hp np hl
  rcases abc_order w hx hu with xu|ux
  · exact ih a ha ⟨e,count_one w,am_one_live w,ab⟩ p u ra pu xu
  exact ⟨s,z,p,u,hs,aq_live w rb nr (roc_live w ha ab),⟨b,hb,rb⟩,hp,
    ag_distrib w ab ra (am_one_right w (cd_axis w hr)) rb,pu,sz,ux,xz⟩

#print axioms abc_smooth_round
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
