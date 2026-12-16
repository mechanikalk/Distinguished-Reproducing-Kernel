import ReturnOrbitMatch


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
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- The origin and a transverse trial at the reference control
the two possible directions before calibration. -/
theorem oc_axes (g : co_stage Q e o) (trial : co_trials Q e o D) :
    (∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z) ∧
    (∀ {y x}, ¬ Origin Q y → Aligned Q e y → sx_quiet Q y x → sx_quiet Q e x) ∧
    ∀ {x}, ¬ Origin Q x → sx_quiet Q e x → ¬ Aligned Q e x := by
  obtain ⟨M,step⟩ := g.2.2.1
  have live := ex_live_e g.1 step
  have zero := g.2.1
  have ne : e≠o := fun eq => live (eq.symm ▸ zero)
  obtain ⟨_,_,r,se,ek,pin⟩ := co_ref trial ne
  have h := sx_graph g.1 zero live
  have self : ¬ sx_quiet Q e e := fun q =>
    zero e (((ex_contact_of g.1 step q).2 _ _ step.2.1).mpr q)
  refine ⟨co_one_time g r se ek pin,?_,?_⟩
  · intro y x ny ey yx
    exact (sc_transfer h).mpr ((ev_axis_quiet (co_axes g)
      ((h.origin _).mp zero) ((aligned_change h _ _).mp ey)
      (fun z => ny ((h.origin _).mpr z)) x).mp ((sc_transfer h).mp yx))
  intro x nx q a
  exact tr_away ((h.origin _).mp zero) (co_axes g)
    (fun k => self ((sc_transfer h).mpr k))
    (fun z => nx ((h.origin _).mpr z)) ((sc_transfer h).mp q) ((aligned_change h _ _).mp a)

/-- A trajectory ending at a live radial point factors through two
identical actions before choosing either face. -/
theorem oc_factor (g : co_stage Q e o) (trial : co_trials Q e o D)
    {W : (X → X → Prop) → X → X → Prop}
    (run : sc_run Q e S W) (sa : S a) (na : ¬ Origin Q a) (ea : Aligned Q e a)
    (m : sc_pair Q M N) : sc_factor Q M (W M) := by
  obtain ⟨angle,next,away⟩ := oc_axes g trial
  have h := run (fun A B =>
    ((∀ x, A x → sx_quiet Q e x) ∧ sc_factor Q M (Chain (B M) M)) ∨
    ((∀ x, A x → Aligned Q e x) ∧ sc_factor Q M (B M)))
    (.inl ⟨fun _ a => a,M,N,m,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩)
    (by
      rintro A B (⟨one,sq⟩|⟨two,sq⟩)
      · refine .inr ⟨?_,sq⟩
        rintro x ⟨y,ny,ay,yx⟩
        exact angle x ⟨y,ny,one _ ay,yx⟩
      refine .inl ⟨?_,sc_extend m sq⟩
      rintro x ⟨y,ny,ay,yx⟩
      exact next ny (two _ ay) yx)
  exact (h.resolve_left fun k => away na (k.1 a sa) ea).2

/-- The column can always be obtained from the same initial hit.
No target-specific choice of isolating comparison is necessary. -/
theorem oc_of_trials (g : co_stage Q e o) (d : Bridge Q Q D)
    (trial : co_trials Q e o D) (ef : sx_quiet Q e f) (fe : D f e)
    (eu : Q e u) : oc_matches Q e o u D := by
  intro a ra
  rcases trial a ra with eq|⟨M,N,S,k,m,w,sa,ak,_,_⟩
  · exact .inl eq
  have na : ¬ Origin Q a := fun z => z k ak
  obtain ⟨_,r,ea⟩ := co_trace m w
  obtain ⟨H,J,p,_,sq⟩ := oc_factor g trial r sa na ⟨a,ra,fun _ => Iff.rfl⟩ m
  obtain ⟨x,ex,xa⟩ := (sq _ _).mp ea
  obtain ⟨v,uv⟩ := p.2.1.1 u
  have nf : ¬ Origin Q f := fun z => (d.origin fe).mp z u eu
  have fa := co_along g (fun z => z u eu) na ra (co_reverse g nf ef)
  have matchA := (p.2.2 ex uv).mp eu
  refine .inr ⟨H,J,v,p,co_of_natural d p (mt_every g d trial p) eu,uv,?_⟩
  intro z
  constructor
  · rintro ⟨sz,ma⟩
    obtain ⟨l,vl⟩ := p.2.1.1 v
    have zl := (oc_preimage p vl z).mp ma
    have row := ge_touch (co_on_line g a z ⟨a,ra,fun _ => Iff.rfl⟩
      ((oc_axes g trial).1 z sz)) ((p.2.2 xa vl).mp matchA) zl
    exact co_distinct g ra (fun t => (row t).symm)
  rintro rfl
  exact ⟨⟨f,nf,ef,fa⟩,x,xa,matchA⟩

#print axioms oc_axes
#print axioms oc_factor
#print axioms oc_of_trials
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
