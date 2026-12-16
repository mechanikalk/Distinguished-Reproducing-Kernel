import ReturnSignedJoint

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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {G G' : (X → Prop) → X → Prop}

/-- In each concrete solution the negative of an unrepresented compact
    factor is invertible in the signed states. Its inverse is the negative
    of the corresponding reciprocal gap. Neither represents a point. -/
theorem sd_gap {S : Nat → X → Prop} (j : hr_gap K L e f o S) :
    ¬ hr_hit (Links K) e o ∧
    (sd_fixed (Links K) e f o ↔ ∀ P : Prop, ¬ P ∨ ¬ ¬ P) ∧
    ∃ U V, mc_state (Links K) e f U ∧ mc_state (Links K) e f V ∧
      ¬ U o ∧ ¬ V o ∧
      sd_eq (sd_mul (Links K) e f o U V) (mc_point (Links K) e f e) ∧
      ¬ mc_real (Links K) e f U ∧ ¬ mc_real (Links K) e f V := by
  have law := j.1.2.1
  have s := j.1.2.2.1
  have p := s.1.spine
  have bd := (hr_fixed_iff law s j.1.1).mp j.2.1
  have nh := hr_bound_excludes s bd
  refine ⟨?_,(sd_fixed_iff law s).trans ⟨And.right,fun wem => ⟨nh,wem⟩⟩,?_⟩
  · intro hit
    obtain ⟨D,d,_,_,miss⟩ := j.2.2.2.2.2.2.2
    obtain ⟨c,member⟩ := hit D d
    obtain ⟨a,b,ab,bad⟩ := miss c
    exact bad (member a b ab)
  obtain ⟨_,U,W,_,_,data,_,_,bad,_⟩ := pm_small_gap j (lub_unit_positive s)
  obtain ⟨_,u,w,a,_,_,i,_,inv,_⟩ := data
  have ur : ¬ mc_real (Links K) e f U := fun real =>
    bad ((pm_shift_real s (pm_unit_pos s) a
      ⟨e,adjoint_unit p,fun _ => Iff.rfl⟩ i).mp real)
  have wr := fun rw => ur ((pm_inv_real law s bd u w inv).mpr rw)
  have neg : ∀ {A}, mc_pos (Links K) e f o A → ¬ mc_real (Links K) e f A →
      ¬ mc_neg (Links K) e f o A o ∧ ¬ mc_real (Links K) e f (mc_neg (Links K) e f o A) := by
    intro A aa miss
    constructor
    · rintro ⟨b,ub,ob⟩
      have g := Seed.moves p.incidence p.moves
      have fo := adjoint_zero p
      have eq := g.cancel p.origin ob (g.plus_zero fo.1 p.origin)
      have up : lub_upper (Links K) e f A o := eq ▸ ub
      exact miss ⟨o,fo,fun _ => ⟨up.2 _,mc_down s aa.1 aa.2⟩⟩
    rintro ⟨x,fx,eq⟩
    obtain ⟨y,fy,xy⟩ := cx_mirror p fx
    exact miss ⟨y,fy,sd_trans (fun _ => (mc_neg_neg s aa.1).symm)
      (sd_trans (sd_neg_congr (Q:=Links K) (e:=e) (f:=f) (o:=o) eq) (sd_neg_point s fx xy))⟩
  exact ⟨_,_,mc_neg_state s u.1,mc_neg_state s w.1,(neg u ur).1,(neg w wr).1,
    sd_trans (sd_neg_pair law s nh u.1 w.1) (sd_trans (sd_positive law s nh u w) inv),
    (neg u ur).2,(neg w wr).2⟩

#print axioms sd_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
