import OrderEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres Direction
open Flow (Later)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Probes (Entries)
open MotionTest RankTest ReflectionTest ExtensionTest
namespace Mesh

/- One mark already excludes the origin as a meeting. At any cutoff
   work beyond both marks. Its simultaneous fit is nonzero, so the
   same offset o can be used at every cutoff. Both images of o survive. -/
theorem keep_origin {X : Type} {K : X → X → X → Prop} {e f o i j : X} {U : X → X → Prop}
    (r : ReturnsAt K e f o) (m : Mobile (Links K) e f i)
    (run : AxisRun (Links K) e U) (mj : Mark (Links K) e j) (bad : ¬ Fits (Links K) e U o j) :
    Redo K e U o o e := by
  have p := r.spine
  have ops := Seed.moves p.incidence p.moves
  have passes (k) (mk : Mark (Links K) e k) :
      ∃ M N, Pass K e U o k M N ∧ M o o ∧ N o o := by
    have tail {a : X} (ma : Mark (Links K) e a) : Tail (Links K) e (Later (Links K) e a) :=
      ⟨a,ma,fun _ _ t => t⟩
    obtain ⟨l,ml,kl,jl⟩ := take_sample m (both_tails m (tail mk) (tail mj))
    obtain ⟨z,rz,_,fit⟩ := finite_fit r.source.diagonal.tests run ml
    have nz : z ≠ o := fun eq => bad (eq ▸ fit j mj jl)
    obtain ⟨M,N,g,me⟩ :=
      ((datum_axis_orbit r.datum).1 z ((p.aligned_axis z).mpr rz)).resolve_left nz
    obtain ⟨a,ma⟩ := g.1.1 o
    obtain ⟨b,nb⟩ := g.2.1.1 o
    exact ⟨M,N,⟨g,z,z,me,(p.incidence.projective_plus p.moves _ _ _).mpr
      (ops.commute p.origin (ops.plus_zero rz p.origin)),fun _ ms sk => fit _ ms (follow m sk kl)⟩,
      p.pin ((g.zero ma).mp p.origin) ▸ ma,p.pin ((g.swap.zero nb).mp p.origin) ▸ nb⟩
  refine ⟨o,o,o,?_,?_,r.1.1 o⟩
  · intro k mk
    obtain ⟨M,N,g,h,_⟩ := passes k mk
    exact ⟨M,N,g,h⟩
  intro k mk
  obtain ⟨M,N,g,_,h⟩ := passes k mk
  exact ⟨M,N,g,h⟩

open Concise.FieldModel.Escape (den den_pos leftEnd)

/- Give an actual failing mark for each point. The index uses its code
   in a listing and a single rational sample of the diagonal run. -/
theorem misses_at_marks {F : Type} [Fld F] (fix : ∀ x : F, x†=x)
    (dec : ∀ x : F, Decidable (Square x)) (l : Listing F) :
    letI := Cplx.field fix
    ∀ {P : Pt (Cplx F) → Pt (Cplx F) → Prop}, Equivalent Q P →
    ∃ U, PairedRun P pe pf U ∧ ∀ x, ∃ j, Mark P pe j ∧ ¬ Fits P pe U x j := by
  letI := Cplx.field fix
  intro P eq
  let pick := chooseDigit dec l.decode
  obtain ⟨U,run,samples⟩ := rational_run fix eq (leftEnd pick) den den_pos
    (sample F pick) (sample_num fix pick) (sample_speed fix pick (digit_cap dec l.decode))
  refine ⟨U,run,?_⟩
  intro x
  let n := l.encode x.1.re
  let d := den (n+1)
  let m := 4*(d*d)+(n+1)
  have late : n+1 ≤ m := Nat.le_add_left _ _
  have big : 4*(d*d) < m+1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  refine ⟨_,mark_count fix eq m,?_⟩
  intro fit
  let W := fun j u => j = ((Cplx.ofReal (count F m),𝟘) : Pt (Cplx F)) ∧ U j u
  have hit : Intersects P pe W x := by
    rintro j _ u ⟨rfl,hu⟩
    exact fit u hu
  obtain ⟨a,h⟩ := meeting_square fix eq hit m _ ⟨rfl,samples m⟩
  have listed : x.1.re = l.decode n := (l.back _).symm
  rw [addA,listed] at h
  exact avoid fix dec l.decode n late big (sq_add fix sq_prod sq_prod) h

#print axioms keep_origin
#print axioms misses_at_marks
end Mesh
namespace Euclid

theorem origin_survives :
    let G := compactPoint (F:=Complex)
    let K := Entries G
    let P := Links K
    ∃ U, RankTest.Readout G pe po U ∧ (∀ k, Mark P pe k → Agree K (PrefixRedo K pe U k)) ∧
      Redo K pe U po po pe ∧ (∀ x y z, Redo K pe U x y z → Origin P x ∧ Origin P y) := by
  intro G K P
  obtain ⟨r,eq⟩ := ReflectionExamples.model_frame Complex
  obtain ⟨U,run,reject⟩ := Mesh.misses_at_marks stable signTest enumerator eq
  have d := r.source.diagonal.tests
  have ax := (axis_run d).mpr run
  have read := (readout_iff G r).mpr ((MotionTest.trace_iff d).mpr ax)
  have m := twin_mobile d (gap_twin (model_tests Complex) eq (model_twin Complex))
  obtain ⟨j,mj,fail⟩ := reject po
  refine ⟨U,read,fun _ => finite_redo r ax,Mesh.keep_origin r m ax mj fail,(null_test r ax).mp ?_⟩
  rintro ⟨x,h⟩
  obtain ⟨k,mk,bad⟩ := reject x
  exact bad (h k mk)

#print axioms origin_survives
end Euclid
end Concise.FieldModel
