import ReturnKeepLoop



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


local notation "L" => Links K

/-- Resolve a contact on any live direction by moving it to the
    reference direction and transporting the result back. -/
theorem tr_test (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nk : ¬ Origin L k) (x : X) :
    (∃ t, Radial L k t ∧ L x t) ∨ sx_quiet L k x := by
  obtain ⟨y,⟨D,d,ky⟩,al⟩ := rot k
  have br := Transport.links d
  obtain ⟨z,xz⟩ := br.left x
  have py := sc_at ho ax (fun h => nk ((br.origin ky).mpr h)) al
  rcases test z with ⟨t,rt,zt⟩|quiet
  · have pt := sc_at ho ax (fun h => h _ (links_swap zt))
      (show Aligned L e t from ⟨t,rt,fun _ => Iff.rfl⟩)
    obtain ⟨v,vt,_,rv⟩ := br.flip.ray ky (ax.2 y t py pt)
    exact .inl ⟨v,rv,(br.edge xz vt).mpr zt⟩
  obtain ⟨i,oi⟩ := br.left o
  have oo : D o o := ax.pin ne ((br.origin oi).mp ho) ▸ oi
  have ez : Same L e o z :=
    fun t rt => ⟨fun h => (ho t h).elim,fun h => (quiet t rt h).elim⟩
  have kx := br.flip.same ky oo xz ((cm_partner_same py o z).mpr ez)
  exact .inr fun t rt h => ho t ((kx t rt).mpr h)

/-- On translating the selected row to the origin, every class of
    the k projection admits a representative on the reference axis.
    Translation back yields the required intersection. -/
theorem tr_meet (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (p : Generation.Parallel L M) (oe : M o e)
    (nf : ¬ Origin L f) (ef : sx_quiet L e f)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nk : ¬ Origin L k) (hit : ∃ t, Radial L e t ∧ L k t) (uf : L u f) (x : X) :
    ∃ w, L w f ∧ Same L k x w := by
  obtain ⟨T,q,ou⟩ := rl_translate ho ne ax rot p oe u
  obtain ⟨y,yx⟩ := q.onto x
  have finish {a : X} (fa : Same L f o a) (ya : Same L k y a) :
      ∃ w, L w f ∧ Same L k x w := by
    obtain ⟨w,aw⟩ := q.total a
    have uw := (q.compare nf ou aw).mp fa
    exact ⟨w,(uw f (.inl rfl)).mp uf,(q.compare nk yx aw).mp ya⟩
  rcases tr_test ho ne ax rot test nk y with ⟨b,rb,yb⟩|quiet
  · obtain ⟨t,rt,kt⟩ := hit
    have nb : ¬ Origin L b := fun h => h _ (links_swap yb)
    have pb := sc_orbit ho ax rot nk nb (show Aligned L k b from ⟨b,rb,fun _ => Iff.rfl⟩)
    obtain ⟨_,_,m,kb⟩ := id pb
    obtain ⟨v,tv⟩ := m.2.1.1 t
    obtain ⟨a,ra,row⟩ := (m.2.1.2.2 tv e).mp ⟨t,rt,fun _ => Iff.rfl⟩
    have ab := (row b).mpr (links_swap ((m.link kb tv).mp kt))
    have pa := sc_at ho ax (fun h => h _ ab)
      (show Aligned L e a from ⟨a,ra,fun _ => Iff.rfl⟩)
    have ex : Same L e o f :=
      fun z rz => ⟨fun h => (ho z h).elim,fun h => (ef z rz h).elim⟩
    have af := (cm_partner_same pa o f).mpr ex
    have off := sc_reverse ho ax rot nf (x:=a) (fun z rz h => ho z ((af z rz).mpr h))
    exact finish (fun z rz => ⟨fun h => (ho z h).elim,fun h => (off z rz h).elim⟩)
      ((cm_partner_same pb y a).mp (rb_shift_meet (fun _ _ => links_swap) yb ab))
  exact finish ident (fun z rz => ⟨fun h => (quiet z rz h).elim,fun h => (ho z h).elim⟩)

#print axioms tr_test
#print axioms tr_meet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
