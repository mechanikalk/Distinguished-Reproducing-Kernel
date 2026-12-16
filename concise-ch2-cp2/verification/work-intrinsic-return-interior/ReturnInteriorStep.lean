import ReturnInteriorPatch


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

variable {S T U : X → Prop}

/-- Retain old points and all their outputs. In the region U, every
    value obtained by comparing two of those outputs is available
    from a single comparison in the new state read in both orders. -/
def it_step (K : X → X → X → Prop) (U S T : X → Prop) :=
  (∀ x, Growth.Step K S x → T x) ∧
  ∀ c, (∃ u v, cl_emits K S u ∧ cl_emits K S v ∧ U u ∧ U v ∧ K u v c) →
    ∃ a h s t, T a ∧ T h ∧ T s ∧ T t ∧ T c ∧ K a h s ∧ K h a t ∧ U s ∧ U t ∧ K s t c

/-- One old batch with storage gives every open-ball step at once.
    Include its outputs to make the reproduced value available too. -/
theorem it_install (r : ReturnsAt K e f o) (large : cl_larger K S T) :
    ∀ b, it_step K (it_below K b) S (Growth.Step K T) := by
  obtain ⟨_,keep,y,top,_,F,get,_,_,read⟩ := large
  intro b
  refine ⟨fun x hx => .inl (keep x hx),?_⟩
  rintro c ⟨u,v,hu,hv,⟨ub,lt⟩,⟨vb,_⟩,uv⟩
  obtain ⟨a,hit⟩ := get u v hu hv
  obtain ⟨_,_,ta,_,s,t,ts,tt,ay,ya,same,raw⟩ := read _ _ hit
  obtain ⟨m,sm,mm⟩ := top.1
  have ty := keep y (.inr ⟨m,m,sm,sm,mm⟩)
  obtain ⟨x,i,_,_,xi⟩ := hu
  obtain ⟨z,w,_,_,zw⟩ := hv
  have sb := it_strict r xi zw ay ya same ub vb lt
  have st := (raw c).1.mp uv
  obtain ⟨p,_,ab,_⟩ := geometry r
  have fs := Cycle.flip r ay ya
  obtain ⟨_,mul⟩ := p.product fs.radial fs.1
  have ss := line_pair p fs.radial fs mul
  have tt' := line_pair p fs.1 (fs.reverse p) (ab mul)
  have ts' := (Range.radius_iff r tt' ss).mpr (norm_refl p ss.1)
  exact ⟨a,y,s,t,.inl ta,.inl ty,.inl ts,.inl tt,.inr ⟨s,t,ts,tt,st⟩,ay,ya,sb,
    ⟨Range.chain r ts' sb.1,fun bt => sb.2 (Range.chain r bt ts')⟩,st⟩

theorem it_extend (r : ReturnsAt K e f o) (full : cl_full K)
    (fs : Batch S) (live : ∃ x, S x) :
    ∃ T, cl_larger K S T ∧ ∀ b, it_step K (it_below K b) S T := by
  obtain ⟨T,h⟩ := cl_extend r full fs live
  have ft := Release.finite_next r h.1
  have g := nx_larger h ft
  refine ⟨_,g,?_⟩
  intro b
  obtain ⟨_,copy⟩ := it_install r h b
  refine ⟨fun x hx => .inl (h.2.1 x hx),?_⟩
  intro c old
  obtain ⟨a,m,s,t,ta,tm,ts,tt,tc,out⟩ := copy c old
  exact ⟨a,m,s,t,.inr ta,.inr tm,.inr ts,.inr tt,.inr tc,out⟩

/-- The states tested can be supersets of the three old points.
    Their successors can be arbitrary sets. -/
theorem it_three (r : ReturnsAt K e f o) (nb : ¬ Origin (Links K) b)
    (be : Range.Precedes K b e)
    (step : ∀ x y, ∃ S T : X → Prop, S e ∧ S x ∧ S y ∧ it_step K (it_below K b) S T) : cl_full K := by
  apply it_near r nb
  intro x y u v c xe _ ye _ ub vb uv
  obtain ⟨S,T,se,sx,sy,_,next⟩ := step x y
  obtain ⟨a,h,s,t,_,_,_,_,_,ah,ha,sb,_,st⟩ :=
    next c ⟨u,v,⟨x,e,sx,se,xe⟩,⟨y,e,sy,se,ye⟩,ub,vb,uv⟩
  exact ⟨a,h,s,t,ah,ha,st,fun out => ((fi_out r s).mp out).2 (Range.chain r sb.1 be)⟩

theorem it_steps_iff (r : ReturnsAt K e f o) (nb : ¬ Origin (Links K) b)
    (be : Range.Precedes K b e) :
    (∀ x y, ∃ T, Batch T ∧ it_step K (it_below K b)
      (fun z => (z=e ∨ z=x) ∨ z=y) T) ↔ cl_full K := by
  constructor
  · intro step
    apply it_three r nb be
    intro x y
    obtain ⟨T,_,go⟩ := step x y
    exact ⟨_,T,.inl (.inl rfl),.inl (.inr rfl),.inr rfl,go⟩
  intro full x y
  obtain ⟨T,g,go⟩ := it_extend r full
    (Release.insert y (Release.insert x (Release.single e))) ⟨y,.inr rfl⟩
  exact ⟨T,g.1,go b⟩

#print axioms it_step
#print axioms it_install
#print axioms it_extend
#print axioms it_three
#print axioms it_steps_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
