import ReturnCoRank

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

theorem co_angles (g : co_process Q e o G) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z := by
  obtain ⟨_,_,r,se,ek,pin⟩ := co_ref (co_id g) (co_ne g)
  exact co_one_time (co_stage_of g) r se ek pin

theorem co_initial (g : co_process Q e o G) : ct_axis Q e o := by
  obtain ⟨_,_,r,se,_,_⟩ := co_ref (co_id g) (co_ne g)
  have ne := ex_live_e g.1 g.2.1
  obtain ⟨f,nf,fe,_⟩ := er_last r ne se
  have ef := co_reverse (co_stage_of g) ne fe
  exact ⟨⟨_,sc_layer (sc_twice Q e),⟨f,nf,ef,fe⟩,co_angles g⟩,co_axis (co_id g)⟩

theorem co_step (g : co_process Q e o G) : tr_step Q e o G := by
  rcases gr_step_or g.1 g.2.1 (co_initial g) (g.2.2.2.2.1.1) with ⟨x,rx,xx⟩|step
  · exact (er_never g.1 g.2.1.1 g.2.2.1 x rx xx).elim
  exact step


theorem co_away (g : co_process Q e o G) (nx : ¬ Origin Q x) (q : sx_quiet Q e x) :
    ¬ Aligned Q e x := by
  have h := sx_graph g.1 (co_origin g) (ex_live_e g.1 g.2.1)
  exact fun a => tr_away ((h.origin _).mp (co_origin g)) (co_axes (co_stage_of g))
    (fun k => tr_self g.1 (co_origin g) (co_step g) ((sc_transfer h).mpr k))
    (fun z => nx ((h.origin _).mpr z)) ((sc_transfer h).mp q) ((aligned_change h _ _).mp a)

theorem co_next (g : co_process Q e o G) (ny : ¬ Origin Q y) (ey : Aligned Q e y)
    (yx : sx_quiet Q y x) : sx_quiet Q e x := by
  have s := sx_graph g.1 (co_origin g) (ex_live_e g.1 g.2.1)
  exact (sc_transfer s).mpr ((ev_axis_quiet (co_axes (co_stage_of g))
    ((s.origin _).mp (co_origin g)) ((aligned_change s _ _).mp ey)
    (fun z => ny ((s.origin _).mpr z)) x).mp ((sc_transfer s).mp yx))

/-- Moving one layer exchanges perpendicular and reference directions.
Factor the action at the same time without introducing a counter. -/
theorem co_factor (g : co_process Q e o G) {W : (X → X → Prop) → X → X → Prop}
    (run : sc_run Q e S W) (sa : S a) (na : ¬ Origin Q a) (ea : Aligned Q e a)
    (m : sc_pair Q M N) : sc_factor Q M (W M) := by
  have h := run (fun A B =>
    ((∀ x, A x → sx_quiet Q e x) ∧ sc_factor Q M (Chain (B M) M)) ∨
    ((∀ x, A x → Aligned Q e x) ∧ sc_factor Q M (B M)))
    (.inl ⟨fun _ a => a,M,N,m,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩)
    (by
      rintro A B (⟨one,sq⟩|⟨two,sq⟩)
      · refine .inr ⟨?_,sq⟩
        rintro x ⟨y,ny,ay,yx⟩
        exact co_angles g x ⟨y,ny,one _ ay,yx⟩
      refine .inl ⟨?_,sc_extend m sq⟩
      rintro x ⟨y,ny,ay,yx⟩
      exact co_next g ny (two _ ay) yx)
  exact (h.resolve_left fun k => co_away g na (k.1 a sa) ea).2

theorem co_units (g : co_process Q e o G) :
    ∀ D M N, sc_pair Q D D → sc_pair Q M N → rs_natural Q D M := by
  intro D M N d p x y u v t xu xy yt uv
  have f : Bridge Q Q D := ⟨d.1.1,d.1.2.1,fun a b => d.2.2 a b⟩
  exact co_every g f (g.2.2.2.2.2 D d) p xu xy yt uv

theorem co_square (g : co_process Q e o G) (ra : Radial Q e a) :
    a=o ∨ ∃ H J t, sc_pair Q H J ∧ H e t ∧ H t a := by
  rcases co_id g _ ra with eq|⟨M,N,_,k,m,w,sa,ak,_⟩
  · exact .inl eq
  obtain ⟨_,r,ea⟩ := co_trace m w
  obtain ⟨H,J,p,_,sq⟩ := co_factor g r sa
    (fun z => z k ak) ⟨a,ra,fun _ => Iff.rfl⟩ m
  obtain ⟨t,et,ta⟩ := (sq _ _).mp ea
  exact .inr ⟨H,J,t,p,et,ta⟩

theorem co_roots (g : co_process Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) {a : Y} (ra : Radial R E a) :
    ∃ t, Times R E I t t a := by
  obtain ⟨x,dx,_,rx⟩ := d.flip.ray de ra
  rcases co_square g rx with rfl|⟨H,J,t,m,et,tx⟩
  · obtain rfl := sep _ _ (d.same_row dx dz)
    exact ⟨_,p.times_zero_left (zero_axis p.origin)⟩
  obtain ⟨b,db⟩ := d.left t
  have u := ir_pair d m
  have eb : ir_push F H E b := ⟨_,_,de,db,et⟩
  exact ⟨b,sc_product p u eb ((p.aligned_axis _).mp (u.1.aligned eb)) ⟨_,_,db,dx,tx⟩⟩

#print axioms co_angles
#print axioms co_initial
#print axioms co_step
#print axioms co_away
#print axioms co_next
#print axioms co_factor
#print axioms co_units
#print axioms co_square
#print axioms co_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
