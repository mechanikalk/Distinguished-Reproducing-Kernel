import CrossSum

/- Two fixed probes and the crossing operation give a single word
   for addition on nonzero inputs. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

def chordWord (B : X → X → X) (g k x y : X) : X :=
  B (B (B (B x g) g) (B (B y k) k)) (B (B (B y g) g) (B (B x k) k))

def Chord (Q : X → X → Prop) (g k x y z : X) :=
  ∃ a b c d a' b' c' d' s t,
    CrossAt Q x g a' ∧ CrossAt Q a' g a ∧
    CrossAt Q y k b' ∧ CrossAt Q b' k b ∧
    CrossAt Q y g c' ∧ CrossAt Q c' g c ∧
    CrossAt Q x k d' ∧ CrossAt Q d' k d ∧
    CrossAt Q a b s ∧ CrossAt Q c d t ∧ CrossAt Q s t z

theorem Chord.sound (h : Three Q e f i) (trace : Chord Q g k x y z)
    (opp : Opposite Q e f e j) (ho : Origin Q o)
    (gg : Grid Q e f o j g) (gk : Grid Q e f o e k)
    (rx : Radial Q e x) (ry : Radial Q e y) (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) :
    Plus Q e f x y z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ax,ag,by',bk,cy,cg,dx',dk,l,m,n⟩ := trace
  have p := h.ground.2.moves
  have r := h.ground.2.reflection
  have je := ((p.conj_unit r).2.2 _ gg.2.1).mpr ⟨_,p.times_one r gg.2.1,opp⟩
  have ej := (h.symmetric _ _).mp je
  obtain ⟨_,dx⟩ := p.sum_exists ho rx rx
  obtain ⟨_,dy⟩ := p.sum_exists ho ry ry
  obtain ⟨_,sum⟩ := p.sum_exists ho rx ry
  have eq := crossing_chords h l m n opp nx dx dy sum
    (crossing_lift h ax ag rx nx dx ho gg ej (.inl rfl))
    (crossing_lift h by' bk ry ny dy ho gk je (.inr opp))
    (crossing_lift h cy cg ry ny dy ho gg ej (.inl rfl))
    (crossing_lift h dx' dk rx nx dx ho gk je (.inr opp))
  exact eq.symm ▸ sum

theorem chord_trace (op : Crossing Q B) (g k x y : X) : Chord Q g k x y (chordWord B g k x y) :=
  ⟨_,_,_,_,_,_,_,_,_,_,op _ _,op _ _,op _ _,op _ _,op _ _,op _ _,op _ _,op _ _,op _ _,op _ _,op _ _⟩

theorem chord_probes (h : Three Q e f i) (op : Crossing Q B) :
    ∃ g k, ∀ x y, Radial Q e x → Radial Q e y → ¬ Origin Q x → ¬ Origin Q y →
      Plus Q e f x y (chordWord B g k x y) := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,neg,sq⟩ := h.square
  obtain ⟨_,gg⟩ := p.make _ _ (zero_axis ho) (product_axis sq)
  obtain ⟨_,gk⟩ := p.make _ e (zero_axis ho) (.inl rfl)
  exact ⟨_,_,fun x y => Chord.sound h (chord_trace op _ _ x y) neg ho gg gk⟩

#print axioms chordWord
#print axioms Chord
#print axioms Chord.sound
#print axioms chord_trace
#print axioms chord_probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
