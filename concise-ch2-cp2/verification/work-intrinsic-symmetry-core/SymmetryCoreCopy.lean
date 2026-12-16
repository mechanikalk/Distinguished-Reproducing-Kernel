import SymmetryCoreThin
import SymmetryCoreProducts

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

variable {M N : X → X → Prop}

variable {a' b' : Option X}
variable {M' N' : Option X → Option X → Prop}
local notation "πf" => sc_thin_name f
local notation "R" => sc_thin_pull f Q

theorem sc_copy_up (p : sc_pair Q M N) :
    sc_pair R (sc_thin_pull f M) (sc_thin_pull f N) :=
  ⟨sc_thin_up_line p.1,sc_thin_up_line p.2.1,fun a b => p.2.2 a b⟩

theorem sc_copy_down (p : sc_pair R M' N') :
    sc_pair Q (sc_thin_down f M') (sc_thin_down f N') := by
  refine ⟨sc_thin_down_line p.1,sc_thin_down_line p.2.1,?_⟩
  rintro _ _ _ _ ⟨x,u,rfl,rfl,m⟩ ⟨y,v,rfl,rfl,n⟩
  exact p.2.2 m n

/-- On the marked direction even the projected motion remembers the exact names.
    The extra name is confined to a different direction. -/
theorem sc_copy_exact (s : Start Q e f o) (p : sc_pair R M' N')
    (ra : Radial Q e (πf a')) :
    sc_thin_down f M' (πf a') (πf b') ↔ M' a' b' := by
  have h := (start_iff.mp s).realizes.spine
  have m := sc_copy_down p
  constructor
  · intro d
    have rb := h.parallel_axis (sc_parallel h m) (sc_fixed h m) ra d
    obtain ⟨x,y,ha,hb,u⟩ := d
    have rx : Radial Q e (πf x) := ha.symm ▸ ra
    have ry : Radial Q e (πf y) := hb.symm ▸ rb
    have xa : x=a' := (sc_thin_unique s rx).trans ((congrArg some ha).trans (sc_thin_unique s ra).symm)
    have yb : y=b' := (sc_thin_unique s ry).trans ((congrArg some hb).trans (sc_thin_unique s rb).symm)
    exact xa ▸ yb ▸ u
  exact fun m => ⟨_,_,rfl,rfl,m⟩

theorem sc_copy_repeat (s : Start Q e f o) (rep : sc_repeat Q e o) :
    sc_repeat R (some e) (some o) := by
  intro a ra
  have r : Radial Q e (πf a) := sc_thin_radial ra
  rcases rep _ r with eq|⟨M,N,p,all⟩
  · exact .inl ((sc_thin_unique s r).trans (congrArg some eq))
  refine .inr ⟨_,_,sc_copy_up (f:=f) p,?_⟩
  intro U V g b
  apply (sc_copy_exact (b':=b) s g r).symm.trans
  apply (all _ _ (sc_copy_down g) (πf b)).trans
  constructor
  · rintro ⟨t,u,v,m,n,k,row⟩
    exact ⟨some t,some u,some v,
      (sc_copy_exact (a':=some e) (b':=some t) s g (.inl rfl)).mp m,
      n,k,(sc_thin_row _ _).mpr row⟩
  rintro ⟨t,u,v,m,n,k,row⟩
  exact ⟨πf t,πf u,πf v,⟨some e,t,rfl,rfl,m⟩,n,k,(sc_thin_row _ _).mp row⟩

theorem sc_copy_all (s : Start Q e f o) (rep : rl_round Q e o) :
    (∀ x y, R x y → R y x) ∧ Origin R (some o) ∧ (∀ x, Origin R x → x=some o) ∧
    sx_step R (some e) (some o) ∧
    (∀ x, ∃ y D, sc_turn R D ∧ D x y ∧ Aligned R (some e) y) ∧
    (∀ x, (∃ t, Radial R (some e) t ∧ R x t) ∨ sx_quiet R (some e) x) ∧
    sx_return R (some e) ∧ sc_repeat R (some e) (some o) ∧ ¬ Thin R := by
  obtain ⟨sy,ho,pin,m,turn,d,r,_,fail⟩ := sc_thin_copy s rep
  refine ⟨sy,ho,pin,m,?_,d,r,sc_copy_repeat s (sc_repeat_of s rep),fail⟩
  intro x
  obtain ⟨y,D,p,h,t⟩ := turn x
  have ne : ¬ Origin R (some e) :=
    fun z => sx_mark (sx_env_of s) ((sc_thin_origin _).mp z)
  exact ⟨y,D,sc_turn_of sy (sx_graph sy ho ne) p,h,t⟩

theorem sc_copy_failure :
    ∃ (Y : Type) (P : Y → Y → Prop) (e o : Y),
      (∀ x y, P x y → P y x) ∧ Origin P o ∧ (∀ x, Origin P x → x=o) ∧
      sx_step P e o ∧
      (∀ x, ∃ y D, sc_turn P D ∧ D x y ∧ Aligned P e y) ∧
      (∀ x, (∃ t, Radial P e t ∧ P x t) ∨ sx_quiet P e x) ∧
      sx_return P e ∧ sc_repeat P e o ∧ ¬ Thin P := by
  obtain ⟨Y,P,a,b,c,_,_,_,rep,st,_⟩ := sx_exists
  exact ⟨Option Y,sc_thin_pull b P,some a,some c,sc_copy_all st rep⟩

#print axioms sc_copy_up
#print axioms sc_copy_down
#print axioms sc_copy_exact
#print axioms sc_copy_repeat
#print axioms sc_copy_all
#print axioms sc_copy_failure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

