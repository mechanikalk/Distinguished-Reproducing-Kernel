import ReturnRadLabTurn


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}

/-- The incoming isolated label is forced onto the reference axis.
Transport the comparison in the opposite slot to isolate e itself. -/
theorem rad_column (g : co_stage Q e o) (q : sx_quiet Q e f) (nf : ¬ Origin Q f)
    (pin : ∀ z, sx_quiet Q f z → Q z e → z=u) :
    Radial Q e u ∧ Q u e ∧ sx_quiet Q f u ∧
      ∃ w, Q e w ∧ ∀ z, sx_quiet Q f z → Q z w → z=e := by
  obtain ⟨M,step⟩ := g.2.2.1
  have back := co_reverse g nf q
  obtain ⟨a,ra,ea⟩ := (step.2.2 _ _ step.2.1).resolve_left (g.2.1 e)
  obtain ⟨⟨H,J,p,ma⟩,_⟩ := (g.2.2.2.2 _ ra).resolve_left (fun eq => g.2.1 _ (eq ▸ g.1 _ _ ea))
  have fa := oc_quiet g.1 p ma back
  have ae := g.1 _ _ ea
  have au := pin a fa ae
  subst u
  obtain ⟨w,we⟩ := p.2.1.2.1 e
  refine ⟨ra,ae,fa,w,(p.2.2 ma we).mpr ae,?_⟩
  intro z fz zw
  obtain ⟨b,zb⟩ := p.1.1 z
  have ba := pin b (oc_quiet g.1 p zb fz) ((p.2.2 zb we).mp zw)
  have za : H z a := ba ▸ zb
  exact co_distinct g (.inl rfl) (sc_row (rb_shift_back p) za ma)

/-- A single pin for one transverse direction at the reference
supplies every other pin. The supplied targets only specify endpoints. -/
theorem rad_trials (g : co_stage Q e o) (q : sx_quiet Q e f)
    (d : Bridge Q Q D) (fe : D f e)
    (pin : ∀ z, sx_quiet Q f z → Q z e → z=u)
    (angles : ∀ a, Radial Q e a → a=o ∨ ∃ H J, sc_pair Q H J ∧ co_overlap Q D H ∧
      ∃ x, H e x ∧ H x a) : co_trials Q e o D := by
  obtain ⟨M,step⟩ := g.2.2.1
  have nf : ¬ Origin Q f := fun z => ex_live_e g.1 step ((d.origin fe).mp z)
  have back := co_reverse g nf q
  obtain ⟨_,_,_,w,ew,one⟩ := rad_column g q nf pin
  have all := co_propagate g nf (co_one_line g ew nf back one)
  suffices r : oc_matches Q e o w D from (oc_trials ew r).1
  intro a ra
  rcases angles a ra with eq|⟨H,J,p,c,x,ex,xa⟩
  · exact .inl eq
  obtain ⟨v,wv⟩ := p.2.1.1 w
  have xv := (p.2.2 ex wv).mp ew
  refine .inr ⟨H,J,v,p,c,wv,?_⟩
  intro z
  constructor
  · rintro ⟨sz,y,yz,yv⟩
    obtain ⟨t,vt⟩ := p.2.1.1 v
    have row := ge_touch (co_on_line g a z ⟨a,ra,fun _ => Iff.rfl⟩ (all _ sz))
      ((p.2.2 xa vt).mp xv) ((p.2.2 yz vt).mp yv)
    exact co_distinct g ra (fun i => (row i).symm)
  rintro rfl
  exact ⟨⟨f,nf,q,oc_quiet g.1 (sc_double p) ⟨x,ex,xa⟩ back⟩,x,xa,xv⟩

#print axioms rad_column
#print axioms rad_trials
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
