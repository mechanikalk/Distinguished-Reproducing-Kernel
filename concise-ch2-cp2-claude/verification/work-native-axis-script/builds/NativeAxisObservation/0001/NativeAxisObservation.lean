import NativeAxisCriterion
import NativeAxisCycles

/-! Two observations suffice to test for a return. The blank script
must fail to obtain the singleton containing the origin from empty
inputs. At the unit table and origin key, every lookup must return
the origin. The latter test is equivalent to deterministic lookup
on all point tables. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Plus Times)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i o x y t k : X}

private theorem origin_square (p : PencilMoves Q e f) (ho : Origin Q o) : Times Q e f o o o :=
  ⟨o,e,p.on_axis (zero_axis ho) ho,p.on_axis (.inl rfl) ho,zero_axis ho⟩

private theorem singleton_origin (p : PencilMoves Q e f) (ho : Origin Q o) :
    Cell Q e f o o e := by
  have mo : Mark Q e f o := Mark.zero ho
  have oo := p.plus_zero mo.radial ho
  exact ⟨mo,mo,o,o,o,oo,origin_square p ho,oo,p.commute ho (p.plus_zero (.inl rfl) ho)⟩

private theorem singleton_hit (p : PencilMoves Q e f) (ho : Origin Q o)
    (c : Cell Q e f o o e) : Hit Q e f o e := by
  have square := origin_square p ho
  have unit : Times Q e f o e o :=
    p.transport_ray ho (p.commute ho (p.plus_zero (.inl rfl) ho))
      (p.plus_zero (zero_axis ho) ho) square
  have signal : EqualSignal Q e f o o e :=
    ⟨o,o,o,o,ho,p.plus_zero (zero_axis ho) ho,unit,square,
      p.commute ho (p.plus_zero (.inl rfl) ho)⟩
  exact fun _ first _ => first _ _ _ c signal

theorem blank_of_return (p : PencilMoves Q e f) (m : Mark Q e f x)
    (step : Plus Q e f x e o) (ho : Origin Q o) : Accept Q e f o o e o := by
  obtain ⟨outer,inner⟩ := Machine.return_cycle p m step ho
  have hit : Hit Q e f o o :=
    fun P first next => next _ _ _ outer (singleton_hit p ho inner P first next)
  exact ⟨o,Run.stop ho,fun _ empty push => push _ _ _ inner hit (empty o ho)⟩

theorem blank_iff (p : PencilMoves Q e f) (r : Reflection Q e f i)
    (pr : Projection Q e f) (hb : ¬ Box Q) (ho : Origin Q o) :
    (¬ Accept Q e f o o e o) ↔ NoReturn Q e f := by
  constructor
  · intro fail x y m s hy
    exact fail (blank_of_return p m (p.zero_unique hy ho ▸ s) ho)
  · intro fresh accepted
    have h : Frame Q e f i := ⟨hb,p,r,pr,fresh⟩
    have impossible : Holds Q e f (fun _ => False) o := fun _ => hit_empty h ho
    have ready := (accept_empty h ho).mp accepted
    exact ready_holds h ready impossible o (singleton_hit p ho (singleton_origin p ho))

private theorem locate_zero (c : Cell Q e f x y t) (ho : Origin Q o) : Locate Q e f t o x :=
  fun _ first _ => first _ _ _ c ho

private theorem locate_mark (g : Locate Q e f t k x) : Mark Q e f k :=
  g (fun _ j => Mark Q e f j) (fun _ _ _ _ ho => Mark.zero ho)
    (fun _ _ _ _ _ _ s prev => prev.step s)

theorem lookup_unique (h : Frame Q e f i) (g : Locate Q e f t k x)
    (w : Locate Q e f t k y) : x=y := by
  obtain ⟨_,ho⟩ := h.reflection.origin
  have look := (Machine.canonical_system Q e f).locate
  refine (g (fun u j => Mark Q e f j ∧ ∀ a, Locate Q e f u j a → x=a) ?_ ?_).2 y w
  · intro b u o c hz
    refine ⟨Mark.zero hz,?_⟩
    intro a k
    rcases (look _ _ _).mp k with ⟨_,d,_⟩|⟨_,_,_,_,s,prev⟩
    · exact (cell_injective h c d).1
    · exact False.elim (h.fresh _ _ (locate_mark prev) s hz)
  · intro a b u j l c inc prev
    refine ⟨prev.1.step inc,?_⟩
    intro z k
    rcases (look _ _ _).mp k with ⟨_,_,hz⟩|⟨_,_,_,d,s,tail⟩
    · exact False.elim (h.fresh _ _ prev.1 inc hz)
    · obtain ⟨rfl,rfl⟩ := cell_injective h c d
      obtain rfl := h.moves.cancel ho (h.moves.commute ho inc) (h.moves.commute ho s)
      exact prev.2 z tail

/-- With a return x + e = o, the pair (x, e + e) has the same code
as the pair (o, o). These two heads must differ. -/
theorem lookup_collision (p : PencilMoves Q e f) (r : Reflection Q e f i)
    (m : Mark Q e f x) (step : Plus Q e f x e o) (ho : Origin Q o) :
    Locate Q e f e o x ∧ Locate Q e f e o o ∧ x≠o := by
  have oe := p.commute ho (p.plus_zero (.inl rfl) ho)
  have me : Mark Q e f e := (Mark.zero ho).step oe
  obtain ⟨y,ee⟩ := p.sum_exists ho me.radial me.radial
  have c : Cell Q e f x y e :=
    ⟨m,me.step ee,e,e,o,p.transport ho step ee oe,p.one_times me.radial,p.commute ho step,oe⟩
  refine ⟨locate_zero c ho,locate_zero (singleton_origin p ho) ho,?_⟩
  intro eq
  have same := p.single ho (eq ▸ step : Plus Q e f o e o) oe
  exact p.unit_from_reflection r (same ▸ ho)

theorem lookup_probe_iff (p : PencilMoves Q e f) (r : Reflection Q e f i)
    (pr : Projection Q e f) (hb : ¬ Box Q) (ho : Origin Q o) :
    (∀ x, Locate Q e f e o x → x=o) ↔ NoReturn Q e f := by
  constructor
  · intro probe x y m s hy
    obtain ⟨g,_,ne⟩ := lookup_collision p r m (p.zero_unique hy ho ▸ s) ho
    exact ne (probe x g)
  · intro fresh _ g
    exact lookup_unique (i:=i) ⟨hb,p,r,pr,fresh⟩ g (locate_zero (singleton_origin p ho) ho)

theorem lookup_iff (p : PencilMoves Q e f) (r : Reflection Q e f i)
    (pr : Projection Q e f) (hb : ¬ Box Q) :
    (∀ t k x y, Locate Q e f t k x → Locate Q e f t k y → x=y) ↔ NoReturn Q e f := by
  obtain ⟨o,ho⟩ := r.origin
  exact ⟨fun one => (lookup_probe_iff p r pr hb ho).mp
    (fun _ g => one _ _ _ _ g (locate_zero (singleton_origin p ho) ho)),
    fun fresh _ _ _ _ => lookup_unique (i:=i) ⟨hb,p,r,pr,fresh⟩⟩

#print axioms blank_of_return
#print axioms blank_iff
#print axioms lookup_unique
#print axioms lookup_collision
#print axioms lookup_probe_iff
#print axioms lookup_iff
end Concise.NativeIncidenceDiagram.LocalBook.Axis
