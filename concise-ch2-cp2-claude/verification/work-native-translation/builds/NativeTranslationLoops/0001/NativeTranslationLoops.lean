import NativeTranslationGap

/-! Move either input and its label together by a parallel relation fixing the origin. Agreement on a return to the reference pair detects commutation. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


structure StableMoves (Q : X → X → Prop) (e f o : X) (A : X → X → X → Prop) : Prop where
  seed : A e f e
  first : ∀ {x y z u t} {M : X → X → Prop}, A x y z → Generation.Parallel Q M →
    M o o → M x u → M z t → A u y t
  second : ∀ {x y z v t} {M : X → X → Prop}, A x y z → Generation.Parallel Q M →
    M o o → M y v → M z t → A x v t

def LoopLabel (Q : X → X → Prop) (e f o z : X) :=
  ∀ A, StableMoves Q e f o A → A e f z

theorem loop_seed (Q : X → X → Prop) (e f o : X) : LoopLabel Q e f o e :=
  fun _ g => g.seed

theorem loop_commute (p : Spine Q e f o) (h : ∀ z, LoopLabel Q e f o z → z=e) :
    Commute Q := by
  apply (commute_iff p).mpr
  intro M N m n mo no a b u v ma nb mu nv
  obtain ⟨w,nw⟩ := n.total f
  obtain ⟨r,mr⟩ := m.onto v
  obtain ⟨t,nt⟩ := n.onto r
  have loop : LoopLabel Q e f o t := by
    intro A g
    have first := g.first g.seed m mo ma ma
    have second := g.second first n no nw nv
    have back := g.first second (parallel_reverse m) mo ma mr
    exact g.second back (parallel_reverse n) no nw nt
  obtain rfl := h t loop
  obtain rfl := p.axis_unique (p.parallel_axis n no (.inl rfl) nt)
    (p.parallel_axis n no (.inl rfl) nb) ((n.compare p.unit nt nb).mp ident)
  have ra := p.parallel_axis m mo (.inl rfl) ma
  exact p.axis_unique (p.parallel_axis m mo (p.parallel_axis n no (.inl rfl) nt) mu)
    (p.parallel_axis n no ra nv) ((m.compare p.unit mu mr).mp ident)

theorem loop_generated (p : Spine Q e f o) (h : LoopLabel Q e f o z) :
    GeneratedPair Q e f e f z := by
  have g := generated_stable Q e f
  refine h _ ⟨g.seed,?_,?_⟩
  · intro x y v u t M r m mo mx mv
    obtain ⟨_,me⟩ := m.total e
    exact g.first r (move_scale p m mo me mx) (move_scale p m mo me mv)
  · intro x y v u t M r m mo my mv
    obtain ⟨_,me⟩ := m.total e
    exact g.second r (move_scale p m mo me my) (move_scale p m mo me mv)

theorem loop_radial (p : Spine Q e f o) (h : LoopLabel Q e f o z) : Radial Q e z :=
  h (fun _ _ t => Radial Q e t) ⟨.inl rfl,
    fun r m mo _ mv => p.parallel_axis m mo r mv,
    fun r m mo _ mv => p.parallel_axis m mo r mv⟩

theorem loop_unique (p : Spine Q e f o) (c : Commute Q) (h : LoopLabel Q e f o z) : z=e :=
  (seed_iff p).mpr c z (loop_generated p h)

#print axioms StableMoves
#print axioms LoopLabel
#print axioms loop_seed
#print axioms loop_commute
#print axioms loop_generated
#print axioms loop_radial
#print axioms loop_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
