import NativeDirectionIncidence
import NativeDirectionRay
import NativeDirectionAlign

/-! The weak incidence hypothesis on one column recovers norm closure
and excludes isotropy. The converse constructs actions preserving every
pairing, and covers all points. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

variable (p : ReciprocalPanel Q e f i)
include p

theorem column_nonzero (col : Same Q e e x) : ¬ Origin Q x := by
  obtain ⟨_,r,h⟩ := p.moves.radial_hit p.reflection p.projection
    (x:=e) (.inl rfl) p.incidence.unit
  exact fun ho => ho _ ((col _ r).mp h)

theorem norm_at (r : HasUnit Q x) (pair : Pairing Q e f x x a) :
    Represented Q e f a ∧ (Origin Q a ↔ Origin Q x) := by
  obtain ⟨_,d,u⟩ := r
  obtain ⟨t,n,z⟩ := unit_ray p ((unit_iff p).mp u) d pair
  exact ⟨⟨t,n⟩,z⟩

theorem column_value (r : ColumnRays Q e) (na : Represented Q e f a)
    (sum : Plus Q e f e a b) : Represented Q e f b ∧ ¬ Origin Q b := by
  obtain ⟨v,nv⟩ := na
  obtain ⟨x,g⟩ := p.moves.make e v (.inl rfl) (norm_input nv)
  have one : NormGraph Q e f e e :=
    ⟨e,p.moves.conj_unit p.reflection,p.moves.one_times (.inl rfl)⟩
  have both := norm_at p (r x g.2.2.1) (Basis.grid_pair p g one nv sum)
  exact ⟨both.1,fun z => column_nonzero p g.2.2.1 (both.2.mp z)⟩

theorem increment (r : ColumnRays Q e) : NormStep Q e f :=
  fun _ _ n sum => (column_value p r n sum).1

theorem clean (r : ColumnRays Q e) (x : X) : ¬ Q x x := by
  intro loop
  obtain ⟨_,pair⟩ := p.moves.pairing_exists p.reflection p.projection x x
  obtain ⟨_,ho,sum⟩ := (p.toPanel.edge pair).mp loop
  exact (column_value p r (Basis.represented_diagonal p (increment p r) pair) sum).2 ho

theorem centered (r : ColumnRays Q e) : Basis.Centered Q e := by
  have sums := Basis.sum_norms p (increment p r)
  exact (Basis.centered_iff p).mpr ⟨Basis.triple p (clean p r) sums,sums⟩

theorem centered_motion (c : Basis.Centered Q e) : Transitive Q e := by
  intro x
  obtain ⟨u,S,d,act,g⟩ := row_to_axis p c x
  exact ⟨S,u,bridge_of_pair p act,g,d⟩

theorem transitive_iff : Transitive Q e ↔ Basis.Centered Q e :=
  ⟨fun move => centered p (fun x _ => pull_unit (normalized_unit p) (move x)),centered_motion p⟩

theorem sweep_iff : Sweep Q e ↔ Basis.Centered Q e :=
  ⟨fun d => centered p (d.rays (normalized_unit p)),fun c x _ => centered_motion p c x⟩

theorem all_iff : AllRays Q ↔ Basis.Centered Q e :=
  ⟨fun r => centered p (fun x _ => r x),
   fun c x => pull_unit (normalized_unit p) (centered_motion p c x)⟩

theorem rays_iff : ColumnRays Q e ↔ AllRays Q :=
  ⟨fun r => (all_iff p).mpr (centered p r),fun r x _ => r x⟩

theorem column_iff {A : X → X → X → Prop} (ho : Origin Q o) (a : Flow.Channel Q e A) :
    Sweep Q e ↔ Basis.Column Q e o A :=
  (sweep_iff p).trans ((Basis.centered_iff p).trans (Basis.column_exact p ho a).symm)

theorem bootstrap : Sweep Q e ↔ Basis.Bootstrap Q e f :=
  ⟨fun m => Basis.bootstrap (geometric_iff.mpr p) ((sweep_iff p).mp m),
    fun g => (sweep_iff p).mpr ((Basis.centered_iff p).mpr ⟨g.definite,g.norms⟩)⟩

omit p in
theorem directed (d : Directed Q e f i) : Basis.Bootstrap Q e f :=
  (bootstrap d.panel).mp (relabel_sweep d.directions)

#print axioms clean
#print axioms sweep_iff
#print axioms all_iff
#print axioms column_iff
#print axioms bootstrap
#print axioms directed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
