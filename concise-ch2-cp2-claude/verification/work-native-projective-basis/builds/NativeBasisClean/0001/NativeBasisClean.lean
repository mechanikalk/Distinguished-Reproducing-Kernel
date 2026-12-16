import NativeBasisMeasure
import NativeBasisSum

/-! Equality of readings in the first column gives the scalar norm
increment. If any diagonal were incident, its value would be minus
the unit, a represented norm. Doubling that value would force an
incident diagonal in the first column, where an actual reading exists. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open NativeIncidencePlane (Origin Radial Pairing Same)
open Seed (ReciprocalPanel NormStep Represented norm_input norm_output)
open PencilMoves (zero_axis gram_axis)
variable {X : Type} {Q : X → X → Prop} {A : X → X → X → Prop}
variable {e f i o x y t : X}
variable (p : ReciprocalPanel Q e f i)
include p

theorem radial_pair (ho : Origin Q o) (ny : NormGraph Q e f y t) :
    Pairing Q e f y y t := by
  obtain ⟨_,co⟩ := p.moves.conjugate_exists p.reflection (zero_axis ho)
  have no : NormGraph Q e f o o := ⟨_,co,p.mul_zero co.2.1 ho⟩
  exact grid_pair p (p.moves.on_axis (norm_input ny) ho) ny no (p.moves.plus_zero (norm_output ny) ho)

theorem step_of_column (ho : Origin Q o) (a : Flow.Channel Q e A) (col : Column Q e o A) :
    NormStep Q e f := by
  rintro _ _ ⟨v,nv⟩ inc
  obtain ⟨x,g⟩ := p.moves.make e v (.inl rfl) (norm_input nv)
  obtain ⟨y,ry,_,ax,ay⟩ := col x g.2.2.1
  obtain ⟨_,px,py⟩ := (reading_radius p ho a ax ay).mp rfl
  have unit : NormGraph Q e f e e :=
    ⟨e,p.moves.conj_unit p.reflection,p.moves.one_times (.inl rfl)⟩
  obtain ⟨_,ny⟩ := norm_axis p ry
  obtain rfl := p.moves.pairing_unique p.reflection p.projection py (radial_pair p ho ny)
  exact ⟨y,p.moves.pairing_unique p.reflection p.projection px (grid_pair p g unit nv inc) ▸ ny⟩

theorem represented_diagonal (step : NormStep Q e f) (pair : Pairing Q e f x x t) :
    Represented Q e f t := by
  obtain ⟨_,ho⟩ := p.reflection.origin
  obtain ⟨_,_,g⟩ := p.moves.grid.cover x
  obtain ⟨_,nx⟩ := norm_axis p g.1
  obtain ⟨_,ny⟩ := norm_axis p g.2.1
  obtain ⟨_,sum⟩ := p.moves.sum_exists ho (norm_output nx) (norm_output ny)
  have eq := p.moves.pairing_unique p.reflection p.projection (grid_pair p g nx ny sum) pair
  exact eq ▸ sum_norms p step _ _ _ ⟨_,nx⟩ ⟨_,ny⟩ sum

theorem clean_of_reading (a : Flow.Channel Q e A) (ax : A o x y) : ¬ Q x x := by
  have avail : ∃ q t, Projective.metric Q e true o x q t := by
    rcases a with quad|spread
    · exact ⟨y,(quad _ _ _).mp ax⟩
    · obtain ⟨q,m⟩ := (spread _ _ _).mp ax
      exact ⟨q,y,m⟩
  exact ((p.defined o x).mp avail).2

theorem clean_of_column (ho : Origin Q o) (a : Flow.Channel Q e A)
    (col : Column Q e o A) (x : X) : ¬ Q x x := by
  intro loop
  have step := step_of_column p ho a col
  obtain ⟨j,pair⟩ := p.moves.pairing_exists p.reflection p.projection x x
  have nj := represented_diagonal p step pair
  obtain ⟨_,hz,neg⟩ := (p.toPanel.edge pair).mp loop
  have rj := gram_axis pair
  obtain ⟨_,twice⟩ := p.moves.sum_exists ho rj rj
  obtain ⟨v,nv⟩ := sum_norms p step _ _ _ nj nj twice
  have inc := p.moves.regroup p.reflection p.projection p.no_box neg twice
    (p.moves.commute hz (p.moves.plus_zero rj hz))
  obtain ⟨y,g⟩ := p.moves.make e v (.inl rfl) (norm_input nv)
  have unit : NormGraph Q e f e e :=
    ⟨e,p.moves.conj_unit p.reflection,p.moves.one_times (.inl rfl)⟩
  have hit := (p.toPanel.edge (grid_pair p g unit nv inc)).mpr ⟨_,hz,neg⟩
  obtain ⟨_,_,_,ay,_⟩ := col y g.2.2.1
  exact clean_of_reading p a ay hit

#print axioms radial_pair
#print axioms step_of_column
#print axioms represented_diagonal
#print axioms clean_of_reading
#print axioms clean_of_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
