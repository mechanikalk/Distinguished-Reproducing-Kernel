import NativeTableResponseFlip

/-! Reciprocating nonzero outputs twice recovers every axial label. The compact table has a fixed constant label, and the only constant rows occur at the origin. The resulting kernel edges and two notions of transport survive the change. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop} {S : X → X → Prop}

def ReverseLabel (Q : X → X → Prop) (e x y : X) :=
  (Origin Q x ∧ Origin Q y) ∨ Projective.inverse Q e x y

theorem keep_flipped (Q : X → X → Prop) (e : X) (h : KeepsLabels K S) :
    KeepsLabels (Flipped Q e K) S :=
  fun l r _ => exists_congr fun w => and_congr (h l r w) Iff.rfl

variable (p : Spine Q e f o)
include p

theorem reverse_label_value (rx : Radial Q e x) : AxisValue Q e (ReverseLabel Q e x) := by
  have mul := p.incidence.projective_times p.moves
  rcases p.split rx with hx|nx
  · have eq := p.pin hx
    subst x
    refine ⟨o,zero_axis p.origin,.inl ⟨p.origin,p.origin⟩,?_⟩
    rintro z (h|h)
    · exact p.pin h.2
    have g := (mul _ _ _).mp h
    have eq := p.incidence.rays.single g (p.times_zero_left (product_axes g).2)
    exact (p.unit (eq.symm ▸ p.origin)).elim
  obtain ⟨y,ry,_,xy,_,uniq⟩ := p.two_sided_inverse rx nx
  refine ⟨y,ry,.inr ((mul _ _ _).mpr xy),?_⟩
  rintro z (h|h)
  · exact (nx h.1).elim
  · exact uniq z (.inl ((mul _ _ _).mp h))

theorem reverse_label_single (h : ReverseLabel Q e x y) (g : ReverseLabel Q e x z) : y=z := by
  have rx : Radial Q e x := h.elim (fun t => zero_axis t.1) (fun u => u.1)
  obtain ⟨_,_,_,uniq⟩ := reverse_label_value p rx
  exact (uniq _ h).trans (uniq _ g).symm

theorem reverse_label_back (h : ReverseLabel Q e x y) : ReverseLabel Q e y x := by
  rcases h with z|inv
  · exact .inl ⟨z.2,z.1⟩
  have mul := p.incidence.projective_times p.moves
  have g := (mul _ _ _).mp inv
  have nx : ¬ Origin Q x := by
    intro hx
    obtain rfl := p.pin hx
    have eq := p.incidence.rays.single g (p.times_zero_left (product_axes g).2)
    exact p.unit (eq.symm ▸ p.origin)
  obtain ⟨_,_,_,_,s,unique⟩ := p.two_sided_inverse inv.1 nx
  exact .inr ((mul _ _ _).mpr ((unique y (.inl g)).symm ▸ s))

theorem reverse_label_unit : ReverseLabel Q e e e :=
  .inr ((p.incidence.projective_times p.moves _ _ _).mpr (p.unit_left (.inl rfl)))

theorem flipped_value (v : AxisValue Q e (K x y)) : AxisValue Q e (Flipped Q e K x y) := by
  obtain ⟨w,rw,h,uniq⟩ := v
  obtain ⟨u,ru,q,one⟩ := reverse_label_value p rw
  refine ⟨u,ru,⟨w,h,q⟩,?_⟩
  rintro z ⟨b,k,g⟩
  exact one z (uniq b k ▸ g)

theorem flipped_twice (v : ∀ x y, AxisValue Q e (K x y)) :
    Agree (Flipped Q e (Flipped Q e K)) K := by
  intro x y z
  constructor
  · rintro ⟨w,⟨u,k,g⟩,h⟩
    exact reverse_label_single p (reverse_label_back p g) h ▸ k
  · intro k
    obtain ⟨u,ru,ku,uniq⟩ := v x y
    obtain rfl := uniq z k
    obtain ⟨w,_,g,_⟩ := reverse_label_value p ru
    exact ⟨w,⟨_,ku,g⟩,reverse_label_back p g⟩

theorem flipped_keeps (v : ∀ x y, AxisValue Q e (K x y)) (S : X → X → Prop) :
    KeepsLabels K S ↔ KeepsLabels (Flipped Q e K) S := by
  refine ⟨keep_flipped Q e,fun h {x y u w} sx sy z => ?_⟩
  have g := flipped_twice p v
  exact (g x y z).symm.trans ((keep_flipped (K:=Flipped Q e K) (S:=S) Q e h sx sy z).trans (g u w z))

theorem flipped_constant (unit : ∀ z, (∃ x, ConstantRow K x z) ↔ z=e) (x z : X) :
    ConstantRow K x z ↔ ConstantRow (Flipped Q e K) x z := by
  constructor
  · intro h y
    obtain rfl := (unit z).mp ⟨x,h⟩
    exact ⟨_,h y,reverse_label_unit p⟩
  · intro h
    obtain ⟨u,_,g⟩ := h o
    have row : ConstantRow K x u := by
      intro y
      obtain ⟨v,k,t⟩ := h y
      exact reverse_label_single p (reverse_label_back p t) (reverse_label_back p g) ▸ k
    have eq := (unit u).mp ⟨x,row⟩
    subst u
    exact (reverse_label_single p (reverse_label_unit p) g) ▸ row

theorem flipped_kernel (v : ∀ x y, AxisValue Q e (K x y))
    (eq : Equivalent Q (KernelEdges K)) (unit : ∀ z, (∃ x, ConstantRow K x z) ↔ z=e) :
    Equivalent (KernelEdges K) (KernelEdges (Flipped Q e K)) := by
  have rows := flipped_constant p unit
  have zero {z w} (row : ConstantRow K z w) : Origin Q z := by
    intro y hit
    obtain ⟨u,t,k,c⟩ := (eq z y).mp hit
    obtain ⟨_,_,_,uniq⟩ := v z y
    have uw := (uniq u k).trans (uniq w (row y)).symm
    exact p.origin z (p.symmetric ((eq z o).mpr ⟨w,t,row o,uw ▸ c⟩))
  intro x y
  constructor
  · rintro ⟨z,w,k,row⟩
    exact ⟨z,w,⟨z,k,.inl ⟨zero row,zero row⟩⟩,(rows z w).mp row⟩
  · rintro ⟨z,w,⟨u,k,g⟩,row⟩
    have r := (rows z w).mpr row
    have h := zero r
    have uz := reverse_label_single p (reverse_label_back p g) (z:=z) (.inl ⟨h,h⟩)
    exact ⟨z,w,uz ▸ k,r⟩

theorem flipped_same (a : Anchor Q e) (c : Abelian Q e f) (k : Agree K (Dual Q e true)) :
    let L := Flipped Q e K
    (∀ x y, AxisValue Q e (L x y)) ∧ Equivalent (KernelEdges K) (KernelEdges L) ∧
    (∀ x z, ConstantRow K x z ↔ ConstantRow L x z) ∧
    (∀ S, Transport K S ↔ Transport L S) ∧ (∀ S, TableAction K S ↔ TableAction L S) := by
  have v (x y) : AxisValue Q e (K x y) := by
    obtain ⟨_,r,h,one⟩ := dual_value p a c true x y
    exact ⟨_,r,(k _ _ _).mpr h,fun _ g => one _ ((k _ _ _).mp g)⟩
  have unit := read_unit p a c true k
  have eq := flipped_kernel p v (fun x y => (dual_edges p a c x y).trans (k.edges x y).symm) unit
  refine ⟨fun x y => flipped_value p (v x y),eq,flipped_constant p unit,
    fun S => and_congr Iff.rfl (and_congr Iff.rfl (flipped_keeps p v S)),?_⟩
  intro S
  constructor
  · intro t
    exact ⟨t.total,t.onto,fun h g => t.respects ((eq.row _ _).mpr h) ((eq.row _ _).mpr g),
      (flipped_keeps p v S).mp t.compares⟩
  · intro t
    exact ⟨t.total,t.onto,fun h g => t.respects ((eq.row _ _).mp h) ((eq.row _ _).mp g),
      (flipped_keeps p v S).mpr t.compares⟩

#print axioms ReverseLabel
#print axioms keep_flipped
#print axioms reverse_label_value
#print axioms reverse_label_single
#print axioms reverse_label_back
#print axioms reverse_label_unit
#print axioms flipped_value
#print axioms flipped_twice
#print axioms flipped_keeps
#print axioms flipped_constant
#print axioms flipped_kernel
#print axioms flipped_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
