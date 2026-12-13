import NativeFrameCubic
import NativeFrameAxis
import NativeFrameSymmetry

/-! A relabelling fixing the unit fixes all real scalar labels.
For each sign, the two metric outputs are real. The cubic output
at the imaginary mark and the unit distinguishes the two orientations,
also for the reciprocal convention at a pole. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Plus Difference Opposite Inverse Conjugate
  KernelGraph Power Reciprocal)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X} {p : Relabel Q Q}

variable (h : Three Q e f i)
include h

theorem fixed_real_label (pe : p.send e=e) (cx : Conjugate Q e f x x) : p.send x=x := by
  rcases axis_dichotomy h pe with ⟨_,fix⟩|⟨_,star⟩
  · exact fix x cx.1
  obtain ⟨_,m,r,_,_⟩ := h.ground
  exact r.functional m.grid r.origin m.make (star x cx.1) cx

theorem measures_fixed (pe : p.send e=e) (s : Bool) : MeasuresFixed (Metric Q e f s) p.send := by
  intro x y q t
  have eq := p.metric e f s x y q t
  rw [pe] at eq
  have moved := eq.trans ((moved_frame h pe).metric s _ _ _ _).symm
  constructor
  · intro m
    have labels := h.normalized m
    have out := moved.mp m
    rw [fixed_real_label h pe labels.1,fixed_real_label h pe labels.2.1] at out
    exact out
  · intro m
    have labels := h.normalized m
    apply moved.mpr
    rw [fixed_real_label h pe labels.1,fixed_real_label h pe labels.2.1]
    exact m

theorem measured_domains (pe : p.send e=e) (s : Bool) (x y : X) :
    MetricDomain Q e f s x y ↔ MetricDomain Q e f s (p.send x) (p.send y) :=
  (h.mixed_metric.domain s x y).trans ((exists_congr fun q => exists_congr fun t =>
    measures_fixed h pe s x y q t).trans (h.mixed_metric.domain s _ _).symm)

private theorem reciprocal_exists (rx : Radial Q e x) : ∃ y, Reciprocal Q e f x y := by
  obtain ⟨_,m,r,t,_⟩ := h.ground
  rcases m.origin_split r rx with zero|nz
  · exact ⟨x,.inl ⟨zero,zero⟩⟩
  · obtain ⟨_,_,_,inv,_⟩ := m.right_inverse r t rx nz
    exact ⟨_,.inr inv⟩

private theorem reciprocal_inj (a : Reciprocal Q e f x z) (b : Reciprocal Q e f y z) : x=y := by
  obtain ⟨_,m,r,t,_⟩ := h.ground
  have nz {w : X} (inv : Inverse Q e f w z) := (m.factors_nonzero r t inv (m.unit_from_reflection r)).2
  rcases a with a|a <;> rcases b with b|b
  · exact m.zero_unique a.1 b.1
  · exact False.elim (nz b a.2)
  · exact False.elim (nz a b.2)
  · exact m.right_cancel r t h.no_box (nz a) a b

private theorem opposite_form (opp : Opposite Q e f x y) (u : X) :
    Difference Q e f e x u ↔ Plus Q e f e y u := by
  obtain ⟨_,m,r,t,_⟩ := h.ground
  obtain ⟨o,ho,xy⟩ := opp
  have go {w : X} (sum : Plus Q e f e y w) : Plus Q e f x w e :=
    m.regroup r t h.no_box xy (m.commute ho sum) (m.commute ho (m.plus_zero (.inl rfl) ho))
  obtain ⟨_,add⟩ := m.sum_exists ho (.inl rfl) ((m.vertical ho).mpr xy).axes.2.1
  exact ⟨fun d => m.cancel ho (go add) d ▸ add,go⟩

theorem dual_opposite (opp : Opposite Q e f x y) (z : X) :
    KernelGraph Q e f false x e z ↔ ∃ w, Compact Q e f y e w ∧ Reciprocal Q e f w z := by
  obtain ⟨_,m,r,t,_⟩ := h.ground
  obtain ⟨_,ho,add⟩ := id opp
  have axes := ((m.vertical ho).mpr add).axes
  have px := pair_first h (m.on_axis axes.1 ho)
  have py := pair_first h (m.on_axis axes.2.1 ho)
  constructor
  · rintro ⟨_,u,hx,d⟩
    obtain rfl := m.pairing_unique r t hx px
    change Difference Q e f e _ u ∧ ∃ w, Power Q e f u 3 w ∧ Reciprocal Q e f w z at d
    obtain ⟨diff,w,pow,inv⟩ := d
    exact ⟨w,⟨_,u,py,(opposite_form h opp u).mp diff,pow⟩,inv⟩
  · rintro ⟨w,⟨_,u,hy,d⟩,inv⟩
    obtain rfl := m.pairing_unique r t hy py
    change Plus Q e f e _ u ∧ Power Q e f u 3 w at d
    exact ⟨_,u,px,(opposite_form h opp u).mpr d.1,w,d.2,inv⟩

theorem signed_distinguishes (opp : Opposite Q e f i y) (s : Bool) :
    ∃ z, KernelGraph Q e f s i e z ∧ ¬ KernelGraph Q e f s y e z := by
  cases s with
  | true => exact cubic_distinguishes h opp
  | false =>
    obtain ⟨w,rw',c,_⟩ := compact_value h y e
    obtain ⟨z,rz⟩ := reciprocal_exists h rw'
    obtain ⟨o,ho,add⟩ := id opp
    have rev : Opposite Q e f y i := ⟨o,ho,h.ground.2.moves.commute ho add⟩
    refine ⟨z,(dual_opposite h opp z).mpr ⟨w,c,rz⟩,fun bad => ?_⟩
    obtain ⟨_,v,r⟩ := (dual_opposite h rev z).mp bad
    exact cubic_disjoint h opp (reciprocal_inj h r rz ▸ v) c

theorem anti_excludes (pe : p.send e=e) (move : p.send i≠i) (s : Bool) :
    ¬ KernelFixed (KernelGraph Q e f s) p.send := by
  intro fixed
  obtain ⟨_,left,notRight⟩ := signed_distinguishes h ((moved_roots h pe).2.resolve_left move) s
  have right := (fixed i e _).mp left
  rw [pe] at right
  exact notRight right

theorem signed_stabilizer (pe : p.send e=e) (s : Bool) :
    KernelFixed (KernelGraph Q e f s) p.send ↔ p.send i=i := by
  constructor
  · intro fixed
    rcases axis_dichotomy h pe with ⟨eq,_⟩|⟨ne,_⟩
    · exact eq
    · exact False.elim (anti_excludes h pe ne s fixed)
  · intro pi x y z
    obtain ⟨_,m,r,t,_⟩ := h.ground
    obtain ⟨a,pa⟩ := m.pairing_exists r t x y
    have q := (p.pairing e f x y a).mp pa
    rw [pe,axis_fixed h pe pi (PencilMoves.gram_axis pa)] at q
    have pb := ((moved_frame h pe).pairing _ _ _).mpr q
    exact exists_congr fun b => exists_congr fun _ =>
      and_congr (Iff.intro (fun l => m.pairing_unique r t pa l ▸ pb)
        (fun l => m.pairing_unique r t pb l ▸ pa)) Iff.rfl

theorem strict_separation :
    ∃ p : Relabel Q Q, p.send e=e ∧ p.send f=f ∧ Opposite Q e f i (p.send i) ∧
      (∀ x y, Conjugate Q e f x y → p.send x=y) ∧
      (∀ s, MeasuresFixed (Metric Q e f s) p.send) ∧
      ∀ s, ¬ KernelFixed (KernelGraph Q e f s) p.send := by
  obtain ⟨_,p,_,pe,pf,opp,star,_⟩ := two_actions h
  exact ⟨p,pe,pf,opp,star,measures_fixed h pe,anti_excludes h pe (h.opposite_distinct opp).symm⟩

#print axioms fixed_real_label
#print axioms measures_fixed
#print axioms measured_domains
#print axioms dual_opposite
#print axioms signed_distinguishes
#print axioms anti_excludes
#print axioms signed_stabilizer
#print axioms strict_separation
end Concise.NativeIncidenceDiagram.LocalBook.Profile
