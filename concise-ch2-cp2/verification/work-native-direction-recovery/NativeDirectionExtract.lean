import NativeDirectionInterpolate
import NativeDirectionLabels

/-! Recover ordinary pairing values from either of the two cubed
tables. Transport a unit probe and translate the first argument
in both directions. The reciprocal sign reverses the order of the
two translated form values. -/
set_option genInjectivity false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin Pairing AddPoint Plus)
open PencilMoves (gram_axis)
variable {X : Type} {Q S : X → X → Prop} {K : X → X → X → Prop}
variable {e f i x y z u v w k c d : X}

variable (p : ReciprocalPanel Q e f i)
include p

theorem shift_form (b : Bool) (one : Pairing Q e f k y e) (sum : AddPoint Q e f x k z)
    (fx : SignedForm Q e f b x y u) (fz : SignedForm Q e f b z y v) :
    if b then Plus Q e f u e v else Plus Q e f v e u := by
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨a,px,ax⟩ := fx
  obtain ⟨c,pz,cz⟩ := fz
  have inc := m.gram_add r s p.no_box sum px one pz
  cases b
  · change Plus Q e f a u e at ax
    change Plus Q e f c v e at cz
    obtain ⟨_,next⟩ := m.sum_exists ho (.inl rfl) ((m.vertical ho).mpr cz).axes.2.1
    have eq := m.cancel ho (m.regroup r s p.no_box inc next cz) ax
    exact m.commute ho (eq ▸ next)
  · change Plus Q e f e a u at ax
    change Plus Q e f e c v at cz
    obtain ⟨_,next⟩ := m.sum_exists ho ax.1 (.inl rfl)
    exact m.single ho (m.transport ho ax inc next) cz ▸ next

theorem form_pair_eq (b : Bool) (px : Pairing Q e f x y c) (pu : Pairing Q e f u v d)
    (fx : SignedForm Q e f b x y w) (fu : SignedForm Q e f b u v w) : c=d := by
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,x',a⟩ := fx
  obtain ⟨_,u',h⟩ := fu
  obtain rfl := m.pairing_unique r s x' px
  obtain rfl := m.pairing_unique r s u' pu
  cases b
  · exact m.cancel ho (m.commute ho a) (m.commute ho h)
  · exact m.cancel ho a h

theorem motion_sum (g : Bridge Q Q S) (sx : S x u) (sy : S y v) (sz : S z w)
    (sum : AddPoint Q e f x y z) : AddPoint Q e f u v w :=
  (p.incidence.intrinsic_sum p.movements _ _ _).mpr
    ((g.intrinsic sx sy sz).mp ((p.incidence.intrinsic_sum p.movements _ _ _).mp sum))

theorem moved_cubes (b : Bool) (a : Agree K (Dual Q e b)) (act : TableAction K S)
    (sx : S x u) (sy : S y v) :
    ∃ l r t, SignedForm Q e f b x y l ∧ SignedForm Q e f b u v r ∧
      Cube Q e l t ∧ Cube Q e r t := by
  obtain ⟨z,_,hx,_⟩ := p.dual_value b x y
  have hu := (a u v z).mp ((act.compares sx sy z).mp ((a x y z).mpr hx))
  cases b
  · obtain ⟨l,fl,t,cl,j⟩ := hx
    obtain ⟨r,fr,_,cr,k⟩ := hu
    exact ⟨l,r,t,(p.form_iff _ _ _ _).mp fl,(p.form_iff _ _ _ _).mp fr,
      cl,(reciprocal_single p k j) ▸ cr⟩
  · obtain ⟨l,fl,cl⟩ := hx
    obtain ⟨r,fr,cr⟩ := hu
    exact ⟨l,r,z,(p.form_iff _ _ _ _).mp fl,(p.form_iff _ _ _ _).mp fr,cl,cr⟩

theorem moved_pair_eq (fresh : NoReturn Q e) (b : Bool) (a : Agree K (Dual Q e b))
    (act : TableAction K S) (sx : S x u) (sy : S y v)
    (px : Pairing Q e f x y c) (pu : Pairing Q e f u v d) : c=d := by
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨o,ho⟩ := r.origin
  have g := label_bridge p b a act
  rcases m.axis_split r (gram_axis px) (gram_axis pu) with eq|ne
  · exact eq
  have oy : Origin Q y := by
    intro j hit
    obtain ⟨k,neg⟩ := m.point_solve r j o
    have one := (p.opposite_pair ho neg y).mp ((p.symmetric _ _).mp hit)
    obtain ⟨_,sk⟩ := act.total k
    have unit := (Basis.motion_pole p g sk sy).mp one
    obtain ⟨l,plus⟩ := m.point_add r x k
    obtain ⟨q,diff⟩ := m.point_solve r k x
    have sub := m.point_comm r diff
    obtain ⟨_,sl⟩ := act.total l
    obtain ⟨_,sq⟩ := act.total q
    obtain ⟨_,_,_,fx,fu,hx,hu⟩ := moved_cubes p b a act sx sy
    obtain ⟨_,_,_,fl,fl',hl,hl'⟩ := moved_cubes p b a act sl sy
    obtain ⟨_,_,_,fq,fq',hq,hq'⟩ := moved_cubes p b a act sq sy
    have pl := shift_form p b one plus fx fl
    have pl' := shift_form p b unit (motion_sum p g sx sk sl plus) fu fl'
    have mi := shift_form p b one sub fq fx
    have mi' := shift_form p b unit (motion_sum p g sq sk sx sub) fq' fu
    apply ne
    cases b
    · have eq := interpolate_fresh p fresh mi mi' pl pl' hx hu hq hq' hl hl'
      exact form_pair_eq p false px pu (eq ▸ fx) fu
    · have eq := interpolate_fresh p fresh pl pl' mi mi' hx hu hl hl' hq hq'
      exact form_pair_eq p true px pu (eq ▸ fx) fu
  have ov := (g.origin sy).mp oy
  exact (m.pairing_unique r s px (p.pair_zero oy x)).trans
    ((m.zero_unique oy ov).trans (m.pairing_unique r s (p.pair_zero ov u) pu))

theorem pair_of_action_fresh (fresh : NoReturn Q e) (b : Bool) (a : Agree K (Dual Q e b))
    (act : TableAction K S) : PairAction Q e f S := by
  refine ⟨act.total,act.onto,fun l r => act.respects ((label_rows p b a _ _).mpr l)
    ((label_rows p b a _ _).mpr r),?_⟩
  intro x y u v sx sy z
  obtain ⟨_,m,r,s⟩ := p.toPanel
  constructor
  · intro px
    obtain ⟨_,pu⟩ := m.pairing_exists r s u v
    exact (moved_pair_eq p fresh b a act sx sy px pu).symm ▸ pu
  · intro pu
    obtain ⟨_,px⟩ := m.pairing_exists r s x y
    exact moved_pair_eq p fresh b a act sx sy px pu ▸ px

theorem pair_of_action (clean : ∀ x, ¬ Q x x) (b : Bool) (a : Agree K (Dual Q e b))
    (act : TableAction K S) : PairAction Q e f S :=
  pair_of_action_fresh p (p.no_return clean) b a act

theorem action_iff_fresh (fresh : NoReturn Q e) (b : Bool) (a : Agree K (Dual Q e b)) :
    TableAction K S ↔ PairAction Q e f S :=
  ⟨pair_of_action_fresh p fresh b a,action_of_pair p b a⟩

theorem action_iff (clean : ∀ x, ¬ Q x x) (b : Bool) (a : Agree K (Dual Q e b)) :
    TableAction K S ↔ PairAction Q e f S :=
  ⟨pair_of_action p clean b a,action_of_pair p b a⟩

#print axioms shift_form
#print axioms form_pair_eq
#print axioms motion_sum
#print axioms moved_cubes
#print axioms moved_pair_eq
#print axioms pair_of_action_fresh
#print axioms pair_of_action
#print axioms action_iff_fresh
#print axioms action_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
