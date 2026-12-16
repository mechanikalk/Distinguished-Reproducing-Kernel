import TempThreshold
import TempExponents


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release

open NativeIncidencePlane (Power)
variable {i j : Nat} {h k l : X}

/-- For represented weights the shell comparison is literal multiplication.
    At or above saturation, twice the weighted shell is at least one. -/
theorem hot (law : ReturnsAt K e f o) (out : K a a x) {g : X}
    (sg : Shell K e f x d g) (hj : 1 ≤ j) (le : i ≤ j)
    (resp : Response K e f x i j w) (value : Times (Links K) e f g w v) :
    ∃ h, Plus (Links K) e f v v h ∧ NormBelow (Links K) e f e h := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨sw,d',u,b,row,hd,hw,bal⟩ := resp
  obtain rfl := datum_functional law.datum _ _ _ _ row sg.1
  obtain ⟨_,_,t,dbl,dt⟩ := shell_bounds law out sg
  obtain ⟨sd,ed,_⟩ := diagonal law row
  have rw := (product_axes value).2
  obtain ⟨z,wd⟩ := p.product rw (norm_square_fixed p sd).1
  obtain ⟨h,wt⟩ := p.product rw dbl.1
  have ez := rational_hot p anc ab sd sw ed hj hd hw bal le z wd
  exact ⟨h,p.left_dist dbl (ab value) (ab value) wt,
    norm_trans p anc ez (norm_mul p (unit_central ab) sw wd wt dt)⟩

/-- The late-front estimate at a fixed T=b/(2a) strictly below
    saturation. The witness n depends on b and m, independently of a. -/
theorem cool (law : ReturnsAt K e f o) (mk : Mark (Links K) e m) (j : Nat) (hj : 1 ≤ j) :
    ∃ n : Nat, ∀ k, n ≤ k → ∀ x, Front K k x →
      ∀ i, j < i → ∀ d g w v, Shell K e f x d g → Response K e f x i j w →
        Times (Links K) e f g w v →
          ∃ h, Times (Links K) e f m v h ∧ NormLess (Links K) e h e := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨t,pm,_⟩ := powers p mk.radial j
  obtain ⟨n,large⟩ := far law (marked_power p mk pm)
  refine ⟨n,?_⟩
  intro k nk x fx i ji d g w v sg resp gw
  obtain ⟨sw,d',u,b,row,hd,hw,bal⟩ := resp
  obtain rfl := datum_functional law.datum _ _ _ _ row sg.1
  obtain ⟨_,out⟩ := predecessor fx
  obtain ⟨_,gd,_⟩ := shell_bounds law out sg
  obtain ⟨sd,ed,_⟩ := diagonal law row
  have td := large (k+1) (Nat.le.step nk) _ ⟨x,fx,row⟩
  obtain ⟨z,wd⟩ := p.product (product_axes gw).2 (norm_square_fixed p sd).1
  obtain ⟨s,mz⟩ := p.product mk.radial (product_axis wd)
  obtain ⟨h,mv⟩ := p.product mk.radial (product_axis gw)
  have vz := norm_mul p (unit_central ab) sw (ab gw) wd gd
  have hs := norm_mul p (unit_central ab) (nonnegative p anc mk) mv mz vz
  exact ⟨h,mv,norm_strict_right p anc hs
    (rational_cool p anc ab sd sw ed hj hd hw bal ji mk pm td z s wd mz)⟩

#print axioms hot
#print axioms cool
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
