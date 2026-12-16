import NativeBasisClean

/-! The column test only uses readings that the geometry constructs.
It characterizes compact definiteness together with addition of norms.
No limit, interpretation of numerals or characteristic assumption is used. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Flow (Contact Channel Arithmetic UnitMark Decodes Signed)
open Projective (quadrance spread)
variable {A K : X → X → X → Prop}


def Centered (Q : X → X → Prop) (e : X) :=
  ∃ o, Origin Q o ∧ Column Q e o (quadrance Q e true)

def Everywhere (Q : X → X → Prop) (e o : X) (A : X → X → X → Prop) :=
  ∀ x, ∃ y, Radial Q e y ∧ Matches A o x y

theorem quad (Q : X → X → Prop) (e : X) : Channel Q e (quadrance Q e true) :=
  .inl fun _ _ _ => Iff.rfl

theorem spr (Q : X → X → Prop) (e : X) : Channel Q e (spread Q e true) :=
  .inr fun _ _ _ => Iff.rfl

variable (p : ReciprocalPanel Q e f i)
include p

theorem two_zero (clean : ∀ x, ¬ Q x x) (na : NormGraph Q e f a u)
    (nb : NormGraph Q e f b v) (sum : Plus Q e f u v j) (oj : Origin Q j) :
    Origin Q a ∧ Origin Q b := by
  obtain ⟨x,hx⟩ := p.moves.make a b (norm_input na) (norm_input nb)
  have pair := grid_pair p hx na nb sum
  have ox := (p.moves.diagonal_origin p.reflection p.projection p.no_box p.drawing_comm
    (fun t _ => clean t) pair).mp oj
  obtain ⟨ea,eb⟩ := p.moves.point_labels p.reflection (p.moves.on_axis (zero_axis ox) ox) hx
  exact ⟨ea ▸ ox,eb ▸ ox⟩

theorem triple (clean : ∀ x, ¬ Q x x) (sums : NormSum Q e f) : TripleDefinite Q e f := by
  intro a b c u v w j o na nb nc sum tot ho
  obtain ⟨x,nx⟩ := sums _ _ _ ⟨a,na⟩ ⟨b,nb⟩ sum
  obtain ⟨ox,oc⟩ := two_zero p clean nx nc tot ho
  obtain ⟨_,cx,t⟩ := nx
  have oj := (p.moves.norm_zero p.reflection p.projection cx (p.drawing_comm t)).mpr ox
  obtain ⟨oa,ob⟩ := two_zero p clean na nb sum oj
  exact ⟨oa,ob,oc⟩

theorem no_loops (d : TripleDefinite Q e f) (x : X) : ¬ Q x x := by
  intro hit
  obtain ⟨_,_,g⟩ := p.moves.grid.cover x
  obtain ⟨_,na⟩ := norm_axis p g.1
  obtain ⟨_,nb⟩ := norm_axis p g.2.1
  obtain ⟨_,hz⟩ := p.reflection.origin
  obtain ⟨_,sum⟩ := p.moves.sum_exists hz (norm_output na) (norm_output nb)
  obtain ⟨_,ho,neg⟩ := (p.toPanel.edge (grid_pair p g na nb sum)).mp hit
  have ne : NormGraph Q e f e e :=
    ⟨_,p.moves.conj_unit p.reflection,p.moves.one_times (.inl rfl)⟩
  exact p.moves.unit_from_reflection p.reflection
    (d _ _ _ _ _ _ _ _ na nb ne sum (p.moves.commute ho neg) ho).2.2

theorem all_matches (ho : Origin Q o) (a : Channel Q e A) (clean : ∀ x, ¬ Q x x)
    (step : NormStep Q e f) : Everywhere Q e o A := by
  have total (x : X) : ∃ b, A o x b := by
    obtain ⟨q,t,g⟩ := Flow.available p clean o x
    exact a.elim (fun qu => ⟨q,(qu _ _ _).mpr ⟨t,g⟩⟩) (fun sp => ⟨t,(sp _ _ _).mpr ⟨q,g⟩⟩)
  intro x
  obtain ⟨_,pair⟩ := p.moves.pairing_exists p.reflection p.projection x x
  obtain ⟨y,ny⟩ := represented_diagonal p step pair
  exact ⟨y,norm_input ny,(same_radius p ho a x y (total x) (total y)).mpr
    ⟨_,pair,radial_pair p ho ny⟩⟩

theorem column_exact (ho : Origin Q o) (a : Channel Q e A) :
    Column Q e o A ↔ TripleDefinite Q e f ∧ NormSum Q e f := by
  constructor
  · intro col
    have sums := sum_norms p (step_of_column p ho a col)
    exact ⟨triple p (clean_of_column p ho a col) sums,sums⟩
  · rintro ⟨d,sums⟩ x _
    have ne : NormGraph Q e f e e :=
      ⟨_,p.moves.conj_unit p.reflection,p.moves.one_times (.inl rfl)⟩
    exact all_matches p ho a (no_loops p d) (fun _ _ na => sums _ _ _ ⟨_,ne⟩ na) x

theorem centered_iff : Centered Q e ↔ TripleDefinite Q e f ∧ NormSum Q e f := by
  obtain ⟨o,ho⟩ := p.reflection.origin
  exact ⟨fun ⟨_,hz,g⟩ => (column_exact p hz (quad Q e)).mp g,
    fun g => ⟨o,ho,(column_exact p ho (quad Q e)).mpr g⟩⟩

theorem both_readings (ho : Origin Q o) (a : Channel Q e A) :
    Centered Q e ↔ Everywhere Q e o A := by
  constructor
  · rintro ⟨_,hz,col⟩
    exact all_matches p ho a (clean_of_column p hz (quad Q e) col)
      (step_of_column p hz (quad Q e) col)
  · intro all
    exact (centered_iff p).mpr ((column_exact p ho a).mp (fun x _ => all x))

omit p in
theorem centered_reached (h : Three Q e f i) : Centered Q e ↔ ReachedStep Q e f i :=
  (centered_iff (panel_of_three h)).trans
    ⟨fun g => (reached_sum_iff h).mpr g.2,fun r => ⟨reached_definite h r,(reached_sum_iff h).mp r⟩⟩

#print axioms centered_iff
#print axioms both_readings
#print axioms centered_reached
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
