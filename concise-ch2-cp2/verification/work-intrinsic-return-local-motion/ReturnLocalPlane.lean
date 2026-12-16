import ReturnLocalQuiet
import ReturnLocalProbe
import ReturnLocalPivot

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
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- From one transverse contact recover the whole slide and all
    required projections. There is no assumption on repeated names. -/
theorem lm_slide (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    ∃ f M a, ¬ Origin Q f ∧ Slide Q f M ∧ M a o ∧ M o e ∧ Q a e ∧ sx_reach Q e f := by
  have ax := lm_axes g
  have ret := lm_return g s b
  obtain ⟨M,h⟩ := g.2.2.1
  obtain ⟨a,ao,ae⟩ := tr_calibrate g.2.1 h
  obtain ⟨f,u,_,ef,_,uf,_⟩ := h.2.2.1
  have nf : ¬ Origin Q f := fun z => z _ (g.1 _ _ uf)
  exact ⟨f,M,a,nf,tr_all g.1 g.2.1 h g.2.2.2.1 ax ret nf ef,ao,h.2.1,ae,
    fun x => (tr_resolve g.1 g.2.1 h x).imp id (lm_quiet_line g s b ef)⟩

theorem lm_rows (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop),
      Bridge Q R G ∧ ∀ u v, SameRow R u v → u=v := by
  obtain ⟨f,M,a,nf,sl,ao,oe,ae,reach⟩ := lm_slide g s b
  have ne : ¬ Origin Q e := fun z => z _ (g.1 _ _ ae)
  exact rb_rows g.1 g.2.1 ne (lm_axes g) g.2.2.2.1 nf sl ao oe ae reach

theorem lm_plane (t : Thin Q) (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    ∃ f, Spine Q e f o ∧ Anchor Q e := by
  obtain ⟨f,M,a,_,sl,ao,oe,ae,reach⟩ := lm_slide g s b
  have ne : ¬ Origin Q e := fun z => z _ (g.1 _ _ ae)
  have d := sx_graph g.1 g.2.1 ne
  exact sc_spine g.1 g.2.1 t d (lm_axes g) (sc_position d g.2.2.2.1) sl oe ao ae reach

/-- The upper test alone, with the motion witnesses, reconstructs
    the commutative chart before testing moving references. -/
theorem lm_start (t : Thin Q) (g : lm_base Q e o) (s : lm_support Q e) (b : lm_bound Q e) :
    ∃ f, Start Q e f o := by
  obtain ⟨f,p,anc⟩ := lm_plane t g s b
  have ab : Abelian Q e f := lm_pivot_commutative p (fun _ _ => lm_motion p g.2.2.2.2) b
  exact ⟨f,start_iff.mpr ((commute_presents p).mpr ⟨anc,(commute_abelian p).mpr ab⟩)⟩

theorem lm_start_back (st : Start Q e f o) :
    Thin Q ∧ lm_base Q e o ∧ lm_support Q e ∧ lm_bound Q e := by
  obtain ⟨M,sym,t,zero,step,turn,_⟩ := tr_chart_of st
  obtain ⟨⟨_,ax,s⟩,b⟩ := pj_start.mpr ⟨f,st⟩
  have p := st.1.spine
  have pair : ∀ A B, lm_pair Q A B ↔ pj_pair Q A B := fun _ _ => lm_motion p ax
  exact ⟨t,⟨sym,zero,⟨M,step⟩,turn,ax⟩,lm_support_of p pair s,(lm_bound_iff p pair).mpr b⟩

theorem lm_thin : Thin Q ∧ lm_law Q e o ↔ pj_law Q e o := by
  constructor
  · rintro ⟨t,g,s,b,u⟩
    obtain ⟨f,st⟩ := lm_start t g s b
    have k := pj_start.mpr ⟨f,st⟩
    exact ⟨k.1,k.2,(lm_mobile_iff st.1.spine
      (fun _ _ => lm_motion st.1.spine g.2.2.2.2)).mp u⟩
  rintro ⟨base,bound,one⟩
  obtain ⟨f,st⟩ := pj_start.mp ⟨base,bound⟩
  obtain ⟨t,g,s,b⟩ := lm_start_back st
  exact ⟨t,g,s,b,(lm_mobile_iff st.1.spine
    (fun _ _ => lm_motion st.1.spine g.2.2.2.2)).mpr one⟩

#print axioms lm_slide
#print axioms lm_rows
#print axioms lm_plane
#print axioms lm_start
#print axioms lm_start_back
#print axioms lm_thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
