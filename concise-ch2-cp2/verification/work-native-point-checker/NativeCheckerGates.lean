import NativeCheckerSound

/-! The pencil moves, reflection and projection suffice for the high
outputs of both gates. Derive the two truth conditions directly from
scalar product uniqueness and additive cancellation on the grid. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
namespace Concise.NativeIncidenceDiagram.LocalBook.PointCheck
open NativeIncidencePlane (Origin Radial Plus Times Bit Both EitherBit)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b s : X}

private theorem outputs (p : PencilMoves Q e f) (r : Reflection Q e f i)
    (pr : Projection Q e f) (sum : Plus Q e f x y s) (mul : Times Q e f x y a)
    (split : Plus Q e f a b s) :
    (Both Q e f x y z → z=a) ∧ (EitherBit Q e f x y z → z=b) := by
  obtain ⟨_,ho⟩ := r.origin
  refine ⟨fun g => (p.full_rays r pr).single g.2.2 mul,?_⟩
  rintro ⟨_,_,_,_,add,t,d⟩
  obtain rfl := p.single ho add sum
  obtain rfl := (p.full_rays r pr).single t mul
  exact p.cancel ho d split

private theorem read_pair (p : PencilMoves Q e f) (r : Reflection Q e f i)
    (pr : Projection Q e f) (bx : Bit Q e x) (by' : Bit Q e y) (z : X) :
    (Both Q e f x y z → (z=e ↔ x=e ∧ y=e)) ∧
    (EitherBit Q e f x y z → (z=e ↔ x=e ∨ y=e)) := by
  have er : Radial Q e e := .inl rfl
  have rz {x o : X} (hx : Radial Q e x) (ho : Origin Q o) : Times Q e f x o o :=
    ⟨x,e,p.on_axis hx ho,p.on_axis er ho,hx⟩
  rcases bx with hx|hx <;> rcases by' with hy|hy
  · obtain rfl := p.zero_unique hy hx
    have add := p.plus_zero (zero_axis hx) hx
    obtain ⟨both,either⟩ := outputs (z:=z) p r pr add (rz (zero_axis hx) hx) add
    constructor
    · intro g
      obtain rfl := both g
      exact ⟨fun eq => ⟨eq,eq⟩,And.left⟩
    · intro g
      obtain rfl := either g
      exact ⟨Or.inl,fun h => h.elim id id⟩
  · subst y
    have sum := p.commute hx (p.plus_zero er hx)
    obtain ⟨both,either⟩ := outputs (z:=z) p r pr sum (p.times_one r (zero_axis hx)) sum
    constructor
    · intro g
      obtain rfl := both g
      exact ⟨fun eq => ⟨eq,rfl⟩,And.left⟩
    · exact fun g => ⟨fun _ => .inr rfl,fun _ => either g⟩
  · subst x
    have sum := p.plus_zero er hy
    obtain ⟨both,either⟩ := outputs (z:=z) p r pr sum (rz er hy) (p.commute hy sum)
    constructor
    · intro g
      obtain rfl := both g
      exact ⟨fun eq => ⟨rfl,eq⟩,And.right⟩
    · exact fun g => ⟨fun _ => .inl rfl,fun _ => either g⟩
  · subst x
    subst y
    obtain ⟨_,ho⟩ := r.origin
    obtain ⟨_,sum⟩ := p.sum_exists ho er er
    obtain ⟨both,either⟩ := outputs (z:=z) p r pr sum (p.times_one r er) sum
    exact ⟨fun g => ⟨fun _ => ⟨rfl,rfl⟩,fun _ => both g⟩,
      fun g => ⟨fun _ => .inr rfl,fun _ => either g⟩⟩

theorem pencil_gates (p : PencilMoves Q e f) (r : Reflection Q e f i)
    (pr : Projection Q e f) : GateRead Q e f :=
  ⟨p.unit_from_reflection r,fun _ _ z g => (read_pair p r pr g.1 g.2.1 z).2 g,
    fun _ _ z g => (read_pair p r pr g.1 g.2.1 z).1 g⟩

theorem direct_gates (h : Pressure Q e f i) : GateRead Q e f :=
  pencil_gates h.moves h.reflection h.projection

theorem direct_sound {T : Program X} {xs ys ks : List X} (h : Pressure Q e f i)
    (g : Accept Q e f T xs ys ks) (V : X → Prop)
    (valid : ∀ r, r ∈ T → (∀ x, x ∈ r.1 → V x) → V r.2)
    (inputs : ∀ x, x ∈ xs → V x) : ∀ y, y ∈ ys → V y :=
  sound_of_gates (direct_gates h) g V valid inputs

#print axioms outputs
#print axioms read_pair
#print axioms pencil_gates
#print axioms direct_gates
#print axioms direct_sound
end Concise.NativeIncidenceDiagram.LocalBook.PointCheck
