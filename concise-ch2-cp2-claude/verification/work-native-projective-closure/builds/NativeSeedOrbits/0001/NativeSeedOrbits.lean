import NativeSeedAlign
import NativeSeedPositiveMarked
import NativeSeedDifference
import NativeSeedTrace
import NativeSeedDirections

/-! Recover the exact isometry orbits of the reproduced cubic table.
Matching three samples on a single column suffices to move every
point onto the scalar axis. The witnesses are relations on rows. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

variable {K : X → X → X → Prop}

def AllOrbits (K : X → X → X → Prop) :=
  ∃ o e, ConstantRow K o e ∧ ∀ x, ∃ y S,
    Radial (KernelEdges K) e y ∧ TableAction K S ∧ S x y

def Matched (K : X → X → X → Prop) (x y : X) :=
  ∃ a b c, Samples (KernelEdges K) K x x a b c ∧ Samples (KernelEdges K) K y y a b c

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem change_pair (s : SameRow Q x u) (t : SameRow Q y v)
    (j : Pairing Q e f x y z) : Pairing Q e f u v z := by
  obtain ⟨_,_,_,_,_,_,_,_,gx,gy,ca,cb,ma,mb,k⟩ := j
  obtain ⟨_,_,gu⟩ := h.incidence.cover u
  obtain ⟨_,_,gv⟩ := h.incidence.cover v
  obtain ⟨rfl,rfl⟩ := h.incidence.coords h.movements gx gu s
  obtain ⟨rfl,rfl⟩ := h.incidence.coords h.movements gy gv t
  exact ⟨_,_,_,_,_,_,_,_,gu,gv,ca,cb,ma,mb,k⟩

theorem identity : PairAction Q e f (SameRow Q) :=
  ⟨fun x => ⟨x,fun _ => Iff.rfl⟩,fun x => ⟨x,fun _ => Iff.rfl⟩,
   fun a b c t => (a t).symm.trans ((c t).trans (b t)),
   fun a b _ => ⟨h.change_pair a b,h.change_pair (fun z => (a z).symm) (fun z => (b z).symm)⟩⟩
end ReciprocalPanel

theorem align_rows (h : Three Q e f i) (marks : MarkNorms Q e f)
    (xx : Pairing Q e f x x a) (yy : Pairing Q e f y y a) :
    ∃ S, PairAction Q e f S ∧ S x y := by
  have j := panel_of_three h
  rcases row_cases h x y with eq | ne
  · exact ⟨_,j.identity,eq⟩
  obtain ⟨_,p,r,pr⟩ := j.toPanel
  obtain ⟨v,sub⟩ := p.point_solve r y x
  obtain ⟨_,xv⟩ := p.pairing_exists r pr x v
  obtain ⟨_,yv⟩ := p.pairing_exists r pr y v
  obtain ⟨nb,nc⟩ := slopes h marks xx yy ne sub xv yv
  exact ⟨_,j.alignment xx yy sub xv yv nb nc,j.align_base x y⟩

theorem full_orbits (all : AllOrbits K) : ColumnOrbits K := by
  obtain ⟨o,e,k,g⟩ := all
  exact ⟨o,e,k,fun x _ => g x⟩

section
variable (g : RealizesKernel Q e f i K)
include g

theorem exact_orbits (marks : MarkNorms Q e f) (x y : X) :
    (∃ S, TableAction K S ∧ S x y) ↔ Matched K x y := by
  have h := decoded_kernel g
  let d : Relabel Q (KernelEdges K) := ⟨id,fun j => j,fun z => ⟨z,rfl⟩,g.direct_edges⟩
  constructor
  · rintro ⟨_,act,xy⟩
    obtain ⟨j,k,l,s⟩ := samples_exist h x x
    have c := h.correspondence act.total act.onto act.compares
    exact ⟨j,k,l,s,c.samples act.compares xy xy s⟩
  · rintro ⟨_,_,_,sx,sy⟩
    obtain ⟨_,px⟩ := g.1.ground.2.moves.pairing_exists g.1.ground.2.reflection g.1.ground.2.projection x x
    have py := (h.extract sy _).mp (h.fit sx ((d.pairing _ _ _ _ _).mp px))
    obtain ⟨S,act,xy⟩ := align_rows g.1 marks px ((d.pairing _ _ y y _).mpr py)
    exact ⟨S,(g.actions S).mpr act,xy⟩

theorem samples_all : MatchingSamples K ↔ AllOrbits K := by
  refine ⟨?_,fun all => orbit_samples g (full_orbits all)⟩
  intro matchers
  have col := (samples_iff g).mp matchers
  have marks := mark_norms g.1 (column_step g.1 col)
  have axis := (column_iff g.1).mp col
  obtain ⟨_,p,r,t,_⟩ := g.1.ground
  obtain ⟨o,ho⟩ := r.origin
  let d : Relabel Q (KernelEdges K) := ⟨id,fun j => j,fun z => ⟨z,rfl⟩,g.direct_edges⟩
  refine ⟨o,e,(g.constant _ _).mpr ⟨ho,rfl⟩,?_⟩
  intro x
  obtain ⟨a,px⟩ := p.pairing_exists r t x x
  obtain ⟨y,ry,py⟩ := axis x a ((projective_pairing g.1 _ _ _).mpr px)
  obtain ⟨S,act,xy⟩ := align_rows g.1 marks px ((projective_pairing g.1 _ _ _).mp py)
  exact ⟨y,S,(d.radial e y).mp ry,(g.actions S).mpr act,xy⟩

theorem reach_iff : AllOrbits K ↔ ReachedStep Q e f i :=
  (samples_all g).symm.trans ((samples_iff g).trans
    ((column_iff g.1).trans (diagonals_iff g.1)))

theorem marked_iff : MarkedOrbits K ↔ MarkNorms Q e f := by
  refine ⟨orbit_marks g,?_⟩
  intro marks
  have j := decoded_kernel g
  let d : Relabel Q (KernelEdges K) := ⟨id,fun h => h,fun z => ⟨z,rfl⟩,g.direct_edges⟩
  have md : MarkNorms (KernelEdges K) e f := by
    rintro a ⟨n,num⟩
    obtain ⟨x,_,c,m⟩ := marks a ⟨n,(d.numeral e f n.succ a).mpr num⟩
    exact ⟨x,_,(d.conjugate _ _ _ _).mp c,(d.times _ _ _ _ _).mp m⟩
  obtain ⟨o,ho⟩ := g.1.ground.2.reflection.origin
  refine ⟨o,e,(g.constant _ _).mpr ⟨ho,rfl⟩,?_⟩
  intro x a col ma px
  obtain ⟨y,ry,py⟩ := (marked_column_iff j.1).mpr md x a col ma px
  obtain ⟨S,act,xy⟩ := align_rows j.1 md ((projective_pairing j.1 _ _ _).mp px)
    ((projective_pairing j.1 _ _ _).mp py)
  exact ⟨y,S,ry,(j.actions S).mpr act,xy⟩

theorem interpreter_orbits (act : Interpreter Q e i) :
    MarkedOrbits K ∧ ∀ x y, (∃ S, TableAction K S ∧ S x y) ↔ Matched K x y := by
  have marks := uniform_mark_norms g.1 ((uniform_iff_interpreter g.1).mpr act)
  exact ⟨(marked_iff g).mpr marks,exact_orbits g marks⟩
end

theorem Directed.readings (h : Directed Q e f i) (l : Limits Q e f i)
    (act : Interpreter Q e i) :
    Projective.CompleteReadings Q e ∧ TripleDefinite Q e f ∧
    ∀ x y, Q x y ↔ MeasuredEdges (Projective.metric Q e true) x y := by
  have j := joint_iff.mpr ⟨h.panel,l⟩
  have no := h.directions.loops.mpr (fun _ rx =>
    uniform_scalar_no_loop j ((uniform_iff_interpreter j).mpr act) rx)
  have full := (Projective.complete_iff j).mpr no
  exact ⟨full,j.no_loop_iff_triple.mp no,(Projective.returns j).mpr full⟩

#print axioms exact_orbits
#print axioms samples_all
#print axioms reach_iff
#print axioms marked_iff
#print axioms interpreter_orbits
#print axioms Directed.readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
