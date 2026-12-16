import SignedDiagSymmetry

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Conservation of incidence suffices here. Conjugating an old two-leg
    comparison by an arbitrary simultaneous symmetry forces the second
    leg to commute whenever the first one does. -/
theorem sd_binary_other (r : ReturnsAt K e f o) (cm : Covers M) (sym : sd_commutes K M)
    (keep : ∀ {x y u v}, M x u → N y v → (Links K x y ↔ Links K u v)) :
    sd_commutes K N := by
  intro D tr x u v a b xu xv ua vb
  have same : SameRow (Links K) a b := by
    intro z
    obtain ⟨l,lz⟩ := tr.2.1 z
    obtain ⟨i,il⟩ := cm.2 l
    obtain ⟨j,ij⟩ := tr.1 i
    obtain ⟨k,jk⟩ := cm.1 j
    have zk := sd_commute_rows r (sym D tr il ij lz jk)
    have br := Transport.links tr
    have col : Links K z a ↔ Links K z b := (br.edge lz ua).symm.trans
      ((keep il xu).symm.trans ((br.edge ij xv).trans ((keep jk vb).trans (zk b).symm)))
    exact (Iff.intro links_swap links_swap).trans (col.trans (Iff.intro links_swap links_swap))
  exact fun y d => r.rows.2.2 same (show SameRow (Links K) y y from fun _ => Iff.rfl) d

theorem sd_binary_origin (cn : Covers N)
    (keep : ∀ {x y u v}, M x u → N y v → (Links K x y ↔ Links K u v)) (xu : M x u) :
    Origin (Links K) x ↔ Origin (Links K) u := by
  constructor
  · intro zero v hit
    obtain ⟨y,yv⟩ := cn.2 v
    exact zero y ((keep xu yv).mpr hit)
  intro zero y hit
  obtain ⟨v,yv⟩ := cn.1 y
  exact zero v ((keep xu yv).mp hit)

theorem sd_binary_parallel (r : ReturnsAt K e f o) (cm : Covers M) (cn : Covers N)
    (sym : sd_commutes K M)
    (keep : ∀ {x y u v}, M x u → N y v → (Links K x y ↔ Links K u v)) :
    Generation.Parallel (Links K) M := by
  have rev {x y u v} (a : N x u) (b : M y v) : Links K x y ↔ Links K u v :=
    (Iff.intro links_swap links_swap).trans ((keep b a).trans (Iff.intro links_swap links_swap))
  have line := sd_symmetry_line r cn (sd_binary_other r cm sym keep)
    (fun a => sd_binary_origin cm rev a)
  refine ⟨cm.1,cm.2,?_⟩
  intro k x y u v _ xu yv
  constructor
  · intro h t rt
    obtain ⟨s,st⟩ := cn.2 t
    have eq := total_on_line h ((line.2.2 st k).mpr ⟨_,rt,fun _ => Iff.rfl⟩)
    exact (keep xu st).symm.trans (eq.trans (keep yv st))
  intro h t rt
  obtain ⟨s,ts⟩ := cn.1 t
  have eq := total_on_line h ((line.2.2 ts k).mp ⟨_,rt,fun _ => Iff.rfl⟩)
  exact (keep xu ts).trans (eq.trans (keep yv ts).symm)

/-- The first leg acts by the same multiplier everywhere, even if
    only binary incidence was required of the two legs together. -/
theorem sd_binary_scale (r : ReturnsAt K e f o) (cm : Covers M) (cn : Covers N)
    (sym : sd_commutes K M)
    (keep : ∀ {x y u v}, M x u → N y v → (Links K x y ↔ Links K u v))
    (ez : M e z) (xy : M x y) : ProjectiveScale (Links K) e z x y := by
  have par := sd_binary_parallel r cm cn sym keep
  obtain ⟨b,ob⟩ := cm.1 o
  have oo : M o o := r.spine.pin ((sd_binary_origin cn keep ob).mp r.spine.origin) ▸ ob
  exact Paired.move_scale r.spine par oo ez xy

theorem sd_binary_square (r : ReturnsAt K e f o) (cm : Covers M) (cn : Covers N)
    (sym : sd_commutes K M)
    (keep : ∀ {x y u v}, M x u → N y v → (Links K x y ↔ Links K u v))
    (ez : M e z) (zd : M z d) : Times (Links K) e f z z d := by
  have sc := sd_binary_scale r cm cn sym keep ez zd
  exact scaled_value r.spine sc.1 sc

#print axioms sd_binary_other
#print axioms sd_binary_origin
#print axioms sd_binary_parallel
#print axioms sd_binary_scale
#print axioms sd_binary_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
