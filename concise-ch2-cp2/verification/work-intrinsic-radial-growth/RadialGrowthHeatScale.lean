import IntrinsicRowsEntry


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}



variable {n t' : Nat} {g r : X}

/-- Test the shell at every nonnegative scale in the chart. No bound on
    the scales by natural numbers occurs in the definition. -/
def rg_decays (K : X → X → X → Prop) (e f : X) (a b : Nat) :=
  ∀ m, SquareValue (Links K) e f m → ∃ n : Nat, ∀ i, n ≤ i → ∀ x, Front K i x →
    ∀ d g z v u, Shell K e f x d g → Times (Links K) e f m g z →
      Power (Links K) e f z b v → Power (Links K) e f d a u → NormLess (Links K) e v u

theorem rg_decay_of_unique (law : ReturnsAt K e f o) (uniq : Range.Unique K) (lt : t' < n) :
    rg_decays K e f n t' := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  intro m sm
  obtain ⟨h,mh,mh'⟩ := (Range.unique_bound law).mp uniq m sm
  obtain ⟨k,test⟩ := Temperature.below law lt h mh
  refine ⟨k,?_⟩
  intro i ki x fx d g z v u sg mg pz pd
  obtain ⟨_,out⟩ := predecessor fx
  have sq := (shell_bounds law out sg).1
  obtain ⟨_,hg⟩ := p.product mh.radial (product_axes mg).2
  obtain ⟨_,pw,_⟩ := powers p (product_axis hg) t'
  have cent : NormsCentral (Links K) e f := unit_central ab
  exact norm_strict_right p anc
    (Range.power_monotone p anc ab (square_product p cent sm sq mg)
      (square_product p cent (Growth.nonnegative p anc mh) sq hg) pz pw
      (norm_mul p cent sq (ab mg) (ab hg) mh'))
    (test i ki x fx _ _ _ _ _ sg hg pw pd)

/-- Each front contains a term obtained by iterating the original
    diagonal from the isolated point. Its diagonal is a natural mark. -/
theorem rg_marked_front (law : ReturnsAt K e f o) (n : Nat) :
    ∃ x d, Front K n x ∧ K x x d ∧ Projective.Mark (Links K) e d := by
  have p := (Release.geometry law).1
  have step (j : Nat) : ∃ x, Front K j x ∧ Growth.Stage K (j+1) x := by
    induction j with
    | zero =>
      exact ⟨e,⟨o,law.1.1 o⟩,.inr ⟨o,o,p.origin,p.origin,law.1.1 o⟩⟩
    | succ _ ih =>
      obtain ⟨x,a,s⟩ := ih
      obtain ⟨d,_,row,_⟩ := Release.rises law x
      exact ⟨d,⟨x,a,row⟩,.inr ⟨x,x,s,s,row⟩⟩
  obtain ⟨x,fx,s⟩ := step n
  obtain ⟨d,_,row,_⟩ := Release.rises law x
  obtain ⟨_,_,bound⟩ := History.stage_max law (n+2)
  exact ⟨x,d,fx,row,(bound d (.inr ⟨x,x,s,s,row⟩)).1⟩

/-- The shell bounds d ≤ 2g and 1 ≤ d turn a measurement
    at the doubled scale into a bound on the scale itself. -/
theorem rg_shell_scale (law : ReturnsAt K e f o) (sm : SquareValue (Links K) e f m)
    (mm : Plus (Links K) e f m m r) (out : K a a x) (sg : Shell K e f x d g)
    (rg : Times (Links K) e f r g z) : NormBelow (Links K) e f m z := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  obtain ⟨_,_,h,gg,dh⟩ := shell_bounds law out sg
  have rm := (norm_square_fixed p sm).1
  obtain ⟨y,my⟩ := p.product rm (product_axes rg).2
  obtain ⟨u,mu⟩ := p.product rm gg.1
  have eq := p.incidence.single p.moves (p.left_dist gg my my mu)
    (p.left_dist mm (ab my) (ab my) (ab rg))
  subst u
  exact norm_mul p (unit_central ab) sm (p.unit_right rm) mu
    (norm_trans p anc (Temperature.diagonal law sg.1).2.1 dh)

theorem rg_unique_of_decay (law : ReturnsAt K e f o) (pos : 1 ≤ t')
    (test : rg_decays K e f n t') : Range.Unique K := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  apply (Range.unique_bound law).mpr
  intro m sm
  have rm := (norm_square_fixed p sm).1
  obtain ⟨r,mm⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin rm rm
  have sr := square_sum p anc sm sm mm
  obtain ⟨k,all⟩ := test r sr
  obtain ⟨x,d,fx,row,md⟩ := rg_marked_front law k
  obtain ⟨a,out⟩ := predecessor fx
  obtain ⟨g,sg,sq,_⟩ := shell law row
  obtain ⟨z,rg⟩ := p.product mm.1 (norm_square_fixed p sq).1
  obtain ⟨v,pz,_⟩ := powers p (product_axis rg) t'
  obtain ⟨u,pd,ru,_⟩ := powers p md.radial n
  have vu := all k Nat.le.refl x fx d g z v u sg rg pz pd
  obtain ⟨su,eu⟩ := at_power law row pd
  obtain ⟨w,pu,_⟩ := powers p ru t'
  obtain ⟨t,⟨_,⟨_,rfl⟩,one⟩,low⟩ := rational_prefix p anc ab su eu pos pu
  have eq := p.incidence.rays.single one (p.unit_left ru)
  subst t
  have le := norm_trans p anc ((norm_test p anc _ _).mp vu.1) low
  have zu := Range.power_order_reflect p anc ab (square_product p (unit_central ab) sr sq rg)
    su (above_unit p eu) pos pz pu le
  exact ⟨u,marked_power p md pd,norm_trans p anc (rg_shell_scale law sm mm out sg rg) zu⟩

/-- For positive index b, temperature b/(2a) supports decay
    at every represented scale exactly below the ceiling and with
    a unique nonempty radially closed fixed state. -/
theorem rg_sharp (law : ReturnsAt K e f o) (pos : 1 ≤ t') :
    rg_decays K e f n t' ↔ Range.Unique K ∧ t' < n := by
  obtain ⟨p,anc,_⟩ := Release.geometry law
  exact ⟨fun test => ⟨rg_unique_of_decay law pos test,(Temperature.sharp law).mp
    (fun m h => test m (Growth.nonnegative p anc h))⟩,
    fun h => rg_decay_of_unique law h.1 h.2⟩


#print axioms rg_decays
#print axioms rg_decay_of_unique
#print axioms rg_marked_front
#print axioms rg_shell_scale
#print axioms rg_unique_of_decay
#print axioms rg_sharp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
