import AxisSites

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


/-- Growth among targets of exact motions. Each finite nonempty batch
    admits a genuinely new intermediate row on a return to that batch. -/
theorem growth_iff (r : ReturnsAt K e f o) :
    (∀ S : X → Prop, Release.Batch S → (∃ y, S y) →
      (∀ y, S y → ∃ D, Corresponds D K K ∧ Transport K D ∧ D f y) →
      ∃ M x y, Corresponds M K K ∧ Transport K M ∧ M f x ∧ M x y ∧ S y ∧
        ∀ w, S w → ¬ SameRow (Links K) x w) ↔
    (∀ D, Corresponds D K K → Transport K D →
      ∃ M, Corresponds M K K ∧ Transport K M ∧ ∀ x y, D x y → ∃ z, M x z ∧ M z y) := by
  have p := r.spine
  refine Iff.trans ?_ (steps_iff r).symm
  constructor
  · intro grow c unit
    obtain ⟨m,t⟩ := rotation r unit
    obtain ⟨y,fy⟩ := m.1.1 f
    obtain ⟨M,z,w,g,v,fz,zw,eq,_⟩ := grow _ (Release.single y) ⟨y,rfl⟩
      (fun u hu => ⟨_,m,t,show TurnSecond (Links K) e f c f u from hu.symm ▸ fy⟩)
    change w=y at eq
    subst w
    obtain ⟨b,hb,sub⟩ := action_factor r (bit:=false) g v
    have gz := (action_mark p hb false).mp (sub _ _ fz)
    obtain ⟨u,d,bu,ub,gy⟩ := acts_product p gz (sub _ _ zw)
    change b=u at bu
    obtain rfl := bu
    have gc := (rotation_mark p unit).mp fy
    obtain rfl := (p.incidence.coords p.moves gc gy (fun _ => Iff.rfl)).2
    exact ⟨_,hb,ub⟩
  intro halves S batch inh reach
  obtain ⟨_,anc,ab,_⟩ := Release.geometry r
  have axis (x : X) (sx : S x) : ∃ c, UnitFactor (Links K) e f c ∧ Grid (Links K) e f o c x := by
    obtain ⟨_,g,_,fx⟩ := reach x sx
    exact rotation_image r g fx
  obtain ⟨U,fu,unit,read⟩ := axis_list p batch axis
  obtain ⟨z,sz⟩ := inh
  obtain ⟨a,_,gz⟩ := axis z sz
  obtain ⟨c,b,hc,⟨hb,bb⟩,no⟩ := fresh_scalar p anc ab halves fu ⟨a,(read a).mpr ⟨z,sz,gz⟩⟩ unit
  obtain ⟨y,sy,gy⟩ := (read c).mp hc
  obtain ⟨u,v,eq,ub,_,chain⟩ := compose_actions r hb hb false false
  change b=u at eq
  obtain rfl := eq
  obtain rfl := p.incidence.rays.single bb ub
  obtain ⟨x,fx,xy⟩ := (chain f y).mpr ((action_mark p (unit _ hc) false).mpr gy)
  obtain ⟨m,t⟩ := action r hb false
  refine ⟨_,x,y,m,t,fx,xy,sy,?_⟩
  intro w sw same
  obtain ⟨d,_,gw⟩ := axis w sw
  have gx := (action_mark p hb false).mp fx
  obtain rfl := (p.incidence.coords p.moves gx gw same).2
  exact no ((read _).mpr ⟨w,sw,gw⟩)

#print axioms growth_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
