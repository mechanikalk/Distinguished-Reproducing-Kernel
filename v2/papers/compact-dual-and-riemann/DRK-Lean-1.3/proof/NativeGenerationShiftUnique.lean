import NativeGenerationShiftCore

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

/-! ## ReturnBasisShift -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Generation
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {h m x y z u v t : X}
open NativeIncidencePlane (Same)
variable {M : X → X → Prop}

/-- Two points meeting the same row agree on the entire radial test there. -/
theorem rb_shift_meet (sym : ∀ x y, Q x y → Q y x)
    (xt : Q x t) (yt : Q y t) : Same Q t x y := by
  intro z rz
  rcases rz with rfl|h
  · exact ⟨fun _ => yt,fun _ => xt⟩
  exact ⟨fun xz => (h ⟨x,sym _ _ xt,sym _ _ xz⟩).elim,
    fun yz => (h ⟨y,sym _ _ yt,sym _ _ yz⟩).elim⟩

theorem rb_shift_row (sym : ∀ x y, Q x y → Q y x)
    (m : Generation.Parallel Q M)
    (hit : (∃ x, Q x t) → ∃ u v, M u v ∧ Q u t ∧ Q v t)
    (xy : M x y) : Q x t ↔ Q y t := by
  constructor
  · intro xt
    obtain ⟨u,v,uv,ut,vt⟩ := hit ⟨_,xt⟩
    have nt : ¬ Origin Q t := fun z => z _ (sym _ _ xt)
    exact ((m.compare nt uv xy).mp (rb_shift_meet sym ut xt) t (.inl rfl)).mp vt
  intro yt
  obtain ⟨u,v,uv,ut,vt⟩ := hit ⟨_,yt⟩
  have nt : ¬ Origin Q t := fun z => z _ (sym _ _ yt)
  exact ((m.compare nt uv xy).mpr (rb_shift_meet sym vt yt) t (.inl rfl)).mp ut

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

/-! ## NativePencilOrbitGroupCore -/
section
open Seed Generation
variable {X : Type} {Q M : X → X → Prop}

theorem parallel_reverse (m : Generation.Parallel Q M) : Generation.Parallel Q (Reverse M) :=
  ⟨m.onto,m.total,fun n l r => (m.compare n l r).symm⟩

end

/-! ## NativePencilOrbitMotionCore -/
section
open Generation (Slide)
open NativeIncidencePlane (Origin Same)
variable {X : Type} {Q M N D : X → X → Prop} {k l : X}

def Via (D M : X → X → Prop) (x y : X) :=
  ∃ a b, D x a ∧ M a b ∧ D y b

def TracksPencil (Q D : X → X → Prop) (k l : X) :=
  ∀ {x y a b}, D x a → D y b → (Same Q k x y ↔ Same Q l a b)

theorem via_parallel (total : ∀ x, ∃ a, D x a) (onto : ∀ a, ∃ x, D x a)
    (tracks : ∀ k, ¬ Origin Q k → ∃ l, ¬ Origin Q l ∧ TracksPencil Q D k l)
    (m : Generation.Parallel Q M) : Generation.Parallel Q (Via D M) := by
  constructor
  · intro x
    obtain ⟨a,xa⟩ := total x
    obtain ⟨b,ab⟩ := m.total a
    obtain ⟨y,yb⟩ := onto b
    exact ⟨y,a,b,xa,ab,yb⟩
  · intro y
    obtain ⟨b,yb⟩ := total y
    obtain ⟨a,ab⟩ := m.onto b
    obtain ⟨x,xa⟩ := onto a
    exact ⟨x,a,b,xa,ab,yb⟩
  · rintro k x y u v nk ⟨_,_,xa,ab,ub⟩ ⟨_,_,yc,cd,vd⟩
    obtain ⟨_,nl,t⟩ := tracks k nk
    exact (t xa yc).trans ((m.compare nl ab cd).trans (t ub vd).symm)

theorem bridge_pencil (d : Bridge Q Q D) (dk : D k l) : TracksPencil Q D k l :=
  fun xa yb => ⟨d.same dk xa yb,d.flip.same dk xa yb⟩

theorem via_bridge (d : Bridge Q Q D) (m : Generation.Parallel Q M) :
    Generation.Parallel Q (Via D M) := by
  apply via_parallel d.left d.right _ m
  intro k nk
  obtain ⟨l,dk⟩ := d.left k
  exact ⟨l,fun zero => nk ((d.origin dk).mpr zero),bridge_pencil d dk⟩

theorem via_slide (d : Bridge Q Q D) (dk : D k l) (m : Slide Q l M) :
    Slide Q k (Via D M) := by
  refine ⟨via_bridge d m.toParallel,?_⟩
  rintro _ _ ⟨_,_,xa,ab,yb⟩
  exact (bridge_pencil d dk xa yb).mpr (m.along ab)

theorem via_motion (d : Generation.Parallel Q D) (nk : ¬ Origin Q k) (m : Slide Q k M) :
    Slide Q k (Via D M) := by
  refine ⟨via_parallel d.total d.onto (fun l nl => ⟨l,nl,d.compare nl⟩) m.toParallel,?_⟩
  rintro _ _ ⟨_,_,xa,ab,yb⟩
  exact (d.compare nk xa yb).mpr (m.along ab)

theorem parallel_join (m : Generation.Parallel Q M) (n : Generation.Parallel Q N) :
    Generation.Parallel Q (fun x y => ∃ a, M x a ∧ N y a) := by
  constructor
  · intro x
    obtain ⟨a,xa⟩ := m.total x
    obtain ⟨y,ya⟩ := n.onto a
    exact ⟨y,a,xa,ya⟩
  · intro y
    obtain ⟨a,ya⟩ := n.total y
    obtain ⟨x,xa⟩ := m.onto a
    exact ⟨x,a,xa,ya⟩
  · rintro k _ _ _ _ nk ⟨_,xa,ua⟩ ⟨_,yb,vb⟩
    exact (m.compare nk xa yb).trans (n.compare nk ua vb).symm

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

/-! ## NativePolarTransportRegenerate -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Generation
variable {X : Type} {Q P : X → X → Prop}
variable {g z u v : X}
variable {M : X → X → Prop}

theorem parallel_under (g : Equivalent Q P) (m : Generation.Parallel Q M) :
    Generation.Parallel P M :=
  ⟨m.total,m.onto,fun nk u v => (g.same _ _ _).symm.trans
    ((m.compare (fun z => nk ((g.origin _).mp z)) u v).trans (g.same _ _ _))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar

/-! ## NativeRelationalFrameDetection -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e f o a x : X}

def Detects (Q : X → X → Prop) (e f : X) :=
  ∀ x, (∀ t, Radial Q e t ∨ Radial Q f t → ¬ Q x t) → Origin Q x

theorem detects_row (h : Detects Q e f) (sym : ∀ x y, Q x y → Q y x)
    (ho : Origin Q o) (ne : ¬ Origin Q e) (nf : ¬ Origin Q f)
    (m : Generation.Parallel Q M) (ma : M o a) (s : Same Q e a x) (t : Same Q f a x) :
    SameRow Q a x := by
  obtain ⟨y,my⟩ := m.onto x
  have hy : Origin Q y := by
    apply h
    rintro k (r|r) g
    · exact ho k (((m.compare ne ma my).mpr s k r).mpr g)
    · exact ho k (((m.compare nf ma my).mpr t k r).mpr g)
  intro k
  have test (nk : ¬ Origin Q k) : Q a k ↔ Q x k :=
    (m.compare nk ma my).mp (fun z _ => ⟨fun w => (ho z w).elim,
      fun w => (hy z w).elim⟩) k (.inl rfl)
  exact ⟨fun g => (test (fun r => r a (sym a k g))).mp g,
    fun g => (test (fun r => r x (sym x k g))).mpr g⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational

/-! ## NativeSignedMeasuresMeeting -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Generation
variable {X : Type} {Q : X → X → Prop}
variable {n : X}
variable {M N : X → X → Prop}

theorem chain_parallel (m : Generation.Parallel Q M) (n : Generation.Parallel Q N) :
    Generation.Parallel Q (Chain M N) :=
  parallel_join m (parallel_reverse n)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## NativeGenerationShiftUnique -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed
open NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop} {T U : X → X → X → Prop}
variable {o x y z k l u v w : X}

private theorem read_row (h : SameRow Q x y) : Same Q k x y := fun t _ => h t

private theorem pass {a b c d j : X} (h : ProbeSum Q T) (g : ProbeSum Q U)
    (nj : ¬ Origin Q j) (left : Same Q j x a) (right : Same Q j y b)
    (s : T x y z) (t : U x y w) (s' : T a b c) (t' : U a b d)
    (rows : SameRow Q c d) : Same Q j z w :=
  link (h.compatible nj left right s s') (link (read_row rows)
    (flip (g.compatible nj left right t t')))

theorem sum_rows (p : ∃ o, Origin Q o) (four : Four Q)
    (h : ProbeSum Q T) (g : ProbeSum Q U) (s : T x y z) (t : U x y w) :
    SameRow Q z w := by
  obtain ⟨o,ho⟩ := p
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,cd,ac,ad,bc,bd⟩ := four
  obtain ⟨u,xu,uo⟩ := ab x o
  obtain ⟨v,yv,vo⟩ := cd y o
  obtain ⟨_,s₀⟩ := h.total u v
  obtain ⟨_,t₀⟩ := g.total u v
  have self (j : X) : SameRow Q j j := fun _ => Iff.rfl
  have rows := bd (pass h g hb uo ident s₀ t₀ (h.zero ho v).1 (g.zero ho v).1 (self v))
    (pass h g hd ident vo s₀ t₀ (h.zero ho u).2 (g.zero ho u).2 (self u))
  obtain ⟨_,s₁⟩ := h.total u y
  obtain ⟨_,t₁⟩ := g.total u y
  have r₁ := bc (pass h g hb uo ident s₁ t₁ (h.zero ho y).1 (g.zero ho y).1 (self y))
    (pass h g hc ident yv s₁ t₁ s₀ t₀ rows)
  obtain ⟨_,s₂⟩ := h.total x v
  obtain ⟨_,t₂⟩ := g.total x v
  have r₂ := ad (pass h g ha xu ident s₂ t₂ s₀ t₀ rows)
    (pass h g hd ident vo s₂ t₂ (h.zero ho x).2 (g.zero ho x).2 (self x))
  exact ac (pass h g ha xu ident s t s₁ t₁ r₁) (pass h g hc ident yv s t s₂ t₂ r₂)

theorem intrinsic_single (p : ∃ o, Origin Q o) (four : Four Q)
    (s : IntrinsicSum Q x y z) (t : IntrinsicSum Q x y w) : SameRow Q z w := by
  obtain ⟨_,h,g⟩ := s
  obtain ⟨_,l,r⟩ := t
  exact sum_rows p four h l g r

theorem intrinsic_reversible (p : ∃ o, Origin Q o) (slides : Slides Q) (four : Four Q) :
    Reversible Q (IntrinsicSum Q) := by
  obtain ⟨T,h⟩ := reversible_of_origin p slides four
  have fromT {x y z : X} (g : T x y z) : IntrinsicSum Q x y z := ⟨_,h.toProbeSum,g⟩
  refine ⟨⟨fun x y => (h.total x y).imp fun _ => fromT,
    fun ho x => ⟨fromT (h.zero ho x).1,fromT (h.zero ho x).2⟩,?_⟩,
    fun x z => (h.onto x z).imp fun _ => fromT,?_⟩
  · intro k x u y v z w nk sx sy s t
    obtain ⟨_,a⟩ := h.total x y
    obtain ⟨_,b⟩ := h.total u v
    exact link (read_row (intrinsic_single p four s (fromT a)))
      (link (h.compatible nk sx sy a b) (read_row (intrinsic_single p four (fromT b) t)))
  · intro k x y z u v nk s t same
    obtain ⟨_,a⟩ := h.total x y
    obtain ⟨_,b⟩ := h.total x u
    exact h.back nk a b (link (read_row (intrinsic_single p four (fromT a) s))
      (link same (read_row (intrinsic_single p four t (fromT b)))))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
