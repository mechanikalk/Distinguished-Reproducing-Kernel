import NativeSeedMetric

/-! The cube is a pair of multiplications. The reciprocal table uses
the inverse away from zero and returns the origin at zero. The compact
table reconstructs the incidence relation by the constant-row test. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Plus Times Pairing AddPoint Same)
open PencilMoves (zero_axis product_axis signed_axis gram_axis)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z w a b c d u v k t : X} {s : Bool}

def Cube (Q : X → X → Prop) (e a z : X) :=
  ∃ b, Projective.times Q e a a b ∧ Projective.times Q e b a z

def Dual (Q : X → X → Prop) (e : X) (s : Bool) (x y z : X) :=
  ∃ a, Projective.form Q e s x y a ∧
    if s then Cube Q e a z else ∃ d, Cube Q e a d ∧
      ((Origin Q d ∧ Origin Q z) ∨ Projective.inverse Q e d z)

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem cube_value (ra : Radial Q e a) : AxisValue Q e (Cube Q e a) := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨b,square⟩ := p.product_exists r pr ra ra
  obtain ⟨z,next⟩ := p.product_exists r pr (product_axis square) ra
  have rays := p.full_rays r pr
  refine ⟨z,product_axis next,⟨b,(h.times_iff _ _ _).mpr square,(h.times_iff _ _ _).mpr next⟩,?_⟩
  rintro _ ⟨_,u,v⟩
  obtain rfl := rays.single ((h.times_iff _ _ _).mp u) square
  exact rays.single ((h.times_iff _ _ _).mp v) next

theorem cube_zero (g : Cube Q e a z) : Origin Q z ↔ Origin Q a := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,u,v⟩ := g
  have square := (h.times_iff _ _ _).mp u
  have last := (h.times_iff _ _ _).mp v
  constructor
  · intro hz t hit
    have na : ¬ Origin Q a := fun zero => zero t hit
    exact (p.product_nonzero r pr last).mpr
      ⟨(p.product_nonzero r pr square).mpr ⟨na,na⟩,na⟩ hz
  · intro ha t hit
    exact (p.factors_nonzero r pr last (fun zero => zero t hit)).2 ha

theorem reciprocal_value (rd : Radial Q e d) :
    AxisValue Q e (fun z => (Origin Q d ∧ Origin Q z) ∨ Projective.inverse Q e d z) := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  rcases p.origin_split r rd with zero|nz
  · refine ⟨d,rd,.inl ⟨zero,zero⟩,?_⟩
    rintro _ (g|inv)
    · exact p.zero_unique g.2 zero
    · exact False.elim ((p.factors_nonzero r pr ((h.inverse_iff _ _).mp inv)
        (p.unit_from_reflection r)).1 zero)
  · obtain ⟨z,rz,_,inv,_,unique,_⟩ := (h.inverse_laws rd).mp nz
    exact ⟨z,rz,.inr inv,fun _ g => unique _ (.inl (g.resolve_left (fun u => nz u.1)))⟩

theorem dual_value (s : Bool) (x y : X) : AxisValue Q e (Dual Q e s x y) := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨a,g⟩ := p.signed_exists r pr s x y
  obtain ⟨d,rd,cube,unique⟩ := h.cube_value (signed_axis g)
  have f := (h.form_iff _ _ _ _).mpr g
  cases s
  · obtain ⟨z,rz,inv,single⟩ := h.reciprocal_value rd
    refine ⟨z,rz,⟨a,f,d,cube,inv⟩,?_⟩
    rintro _ ⟨b,k,t,c,v⟩
    obtain rfl := p.form_unique r pr ((h.form_iff _ _ _ _).mp k) g
    exact single _ (unique _ c ▸ v)
  · refine ⟨d,rd,⟨a,f,cube⟩,?_⟩
    rintro _ ⟨b,k,c⟩
    obtain rfl := p.form_unique r pr ((h.form_iff _ _ _ _).mp k) g
    exact unique _ c

theorem dual_unique (g : Dual Q e s x y z) (j : Dual Q e s x y w) : z=w := by
  obtain ⟨_,_,_,eq⟩ := h.dual_value s x y
  exact (eq _ g).trans (eq _ j).symm

theorem compact_zero (g : Dual Q e true x y z) : Origin Q z ↔ Q x y := by
  obtain ⟨_,p,_,_⟩ := h.toPanel
  obtain ⟨a,f,c⟩ := g
  obtain ⟨_,pair,add⟩ := (h.form_iff _ _ _ _).mp f
  apply (h.cube_zero c).trans
  apply Iff.trans _ (h.toPanel.edge pair).symm
  exact ⟨fun hz => ⟨_,hz,add⟩,fun ⟨_,ho,t⟩ => p.single ho t add ▸ ho⟩

theorem negative_zero (g : Dual Q e false x y z) : Origin Q z ↔ Pairing Q e f x y e := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨a,f,d,c,v⟩ := g
  have eq : Origin Q z ↔ Origin Q d := by
    rcases v with both|inv
    · exact ⟨fun _ => both.1,fun _ => both.2⟩
    · have nz := p.factors_nonzero r pr ((h.inverse_iff _ _).mp inv) (p.unit_from_reflection r)
      exact ⟨fun hz => False.elim (nz.2 hz),fun hd => False.elim (nz.1 hd)⟩
  obtain ⟨b,pair,sub⟩ := (h.form_iff _ _ _ _).mp f
  apply (eq.trans (h.cube_zero c)).trans
  constructor
  · intro ha
    exact p.single ha (p.plus_zero (gram_axis pair) ha) sub ▸ pair
  · intro unit
    obtain ⟨_,ho⟩ := r.origin
    obtain rfl := p.pairing_unique r pr pair unit
    exact p.cancel ho (p.plus_zero (.inl rfl) ho) sub ▸ ho

theorem dual_one (s : Bool) (ho : Origin Q o) (g : Pairing Q e f x y o) :
    Dual Q e s x y e := by
  obtain ⟨_,p,r,_⟩ := h.toPanel
  have one := (h.times_iff _ _ _).mpr (p.times_one r (.inl rfl))
  have cube : Cube Q e e e := ⟨e,one,one⟩
  have add := p.plus_zero (e:=e) (.inl rfl) ho
  cases s
  · exact ⟨e,(h.form_iff _ _ _ _).mpr ⟨o,g,p.commute ho add⟩,e,cube,.inr one⟩
  · exact ⟨e,(h.form_iff _ _ _ _).mpr ⟨o,g,add⟩,cube⟩

theorem zero_pair (ho : Origin Q o) (y : X) : Pairing Q e f o y o := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,g⟩ := p.pairing_exists r pr o y
  have sum := p.gram_add r pr h.no_box (p.point_zero ho o) g g g
  exact p.cancel ho sum (p.plus_zero (gram_axis g) ho) ▸ g

theorem pair_zero (ho : Origin Q o) (x : X) : Pairing Q e f x o o := by
  obtain ⟨_,p,r,_⟩ := h.toPanel
  obtain ⟨g,_,_,conj⟩ := p.conj_map r
  obtain ⟨_,c⟩ := p.conjugate_exists r (zero_axis ho)
  have zero := (g.origin o).mp ho
  obtain rfl := p.zero_unique (conj c ▸ zero) ho
  exact h.hermitian (h.zero_pair ho x) c

theorem constant (x z : X) : ConstantRow (Dual Q e true) x z ↔ Origin Q x ∧ z=e := by
  constructor
  · intro row
    obtain ⟨_,ho⟩ := h.reflection.origin
    have eq := h.dual_unique (row _) (h.dual_one true ho (h.pair_zero ho x))
    exact ⟨fun y hit => h.incidence.unit (eq ▸ (h.compact_zero (row y)).mpr hit),eq⟩
  · rintro ⟨hx,rfl⟩ y
    exact h.dual_one true hx (h.zero_pair hx y)

theorem direct_edges (x y : X) : Q x y ↔ KernelEdges (Dual Q e true) x y := by
  constructor
  · intro hit
    obtain ⟨_,_,g,_⟩ := h.dual_value true x y
    exact ⟨_,e,g,(h.constant _ _).mpr ⟨(h.compact_zero g).mpr hit,rfl⟩⟩
  · rintro ⟨_,_,g,row⟩
    exact (h.compact_zero g).mp ((h.constant _ _).mp row).1

#print axioms Cube
#print axioms Dual
#print axioms cube_value
#print axioms cube_zero
#print axioms reciprocal_value
#print axioms dual_value
#print axioms dual_unique
#print axioms compact_zero
#print axioms negative_zero
#print axioms dual_one
#print axioms zero_pair
#print axioms pair_zero
#print axioms constant
#print axioms direct_edges

end ReciprocalPanel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

