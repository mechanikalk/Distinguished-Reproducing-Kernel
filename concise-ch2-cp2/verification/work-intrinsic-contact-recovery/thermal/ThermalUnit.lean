import ContactRecoveryEntry

/-!
The incidence test recovers a multiplicative unit. A proposed physical length
requires further equations. We compare two calibrations using the products of
the recovered chart, with κ the common energy times length (ℏ c in the Planck
interpretation). No assumption about a time evolution enters these lemmas.
-/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Thermal
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis cancel_factor)

variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z τ κ ℓ u ℓ' u' N E E' α τ' : X}

/-- A candidate length ℓ and cell energy u satisfy u = τ ℓ³ and u ℓ = κ.
    The sign condition uses the native cone of squared norms. -/
def Cell (Q : X → X → Prop) (e f τ κ ℓ u : X) : Prop :=
  SquareValue Q e f ℓ ∧ ∃ a v, Times Q e f ℓ ℓ a ∧ Times Q e f a ℓ v ∧
    Times Q e f τ v u ∧ Times Q e f u ℓ κ

theorem factors (p : Spine Q e f o) (m : Times Q e f x y z) (nz : ¬ Origin Q z) :
    (¬ Origin Q x) ∧ (¬ Origin Q y) := by
  obtain ⟨rx,ry⟩ := product_axes m
  constructor
  · intro h
    obtain rfl := p.pin h
    exact nz (p.incidence.rays.single (p.times_zero_left ry) m ▸ p.origin)
  intro h
  obtain rfl := p.pin h
  exact nz (p.incidence.rays.single (p.times_zero_right rx) m ▸ p.origin)

/-- For positive x and nonnegative y, x² = y² implies x = y. The common
    multiplier x+y is live by anisotropy, so it can be cancelled. -/
theorem square_injective (p : Spine Q e f o) (ab : Abelian Q e f)
    (sx : SquareValue Q e f x) (sy : SquareValue Q e f y) (nx : ¬ Origin Q x)
    (xx : Times Q e f x x z) (yy : Times Q e f y y z) : x=y := by
  have m := Seed.moves p.incidence p.moves
  have rx := (product_axes xx).1
  have ry := (product_axes yy).1
  obtain ⟨_,sum⟩ := m.sum_exists p.origin rx ry
  obtain ⟨_,xy⟩ := p.product rx ry
  obtain ⟨_,xs⟩ := p.product rx sum.1
  obtain ⟨_,sy'⟩ := p.product sum.1 ry
  have eq := m.single p.origin (p.left_dist sum xx xy xs) (m.commute p.origin (p.right_dist sum xy yy sy'))
  exact cancel_factor p.incidence.rays (norm_sum_live p sx sy nx sum) (ab xs) (eq.symm ▸ sy')

/-- Eliminate u and the cubic contact volume, leaving τ (ℓ²)² = κ. -/
theorem fourth (p : Spine Q e f o) (c : Cell Q e f τ κ ℓ u) :
    ∃ a w, Times Q e f ℓ ℓ a ∧ Times Q e f a a w ∧ Times Q e f τ w κ := by
  obtain ⟨_,a,v,sq,cube,load,act⟩ := c
  obtain ⟨w,ww⟩ := p.product (product_axis sq) (product_axis sq)
  obtain ⟨_,pwr⟩ := p.product (product_axes load).1 (product_axis ww)
  have eq := p.mul_assoc load (p.associate cube sq ww) act pwr
  exact ⟨a,w,sq,ww,eq.symm ▸ pwr⟩

/-- A fixed nonzero energy-length product and a common saturation density
    determine at most one length and one energy per cell. -/
theorem unique (h : Contact.Test Q e f ∧ (¬ ∀ x y, Q x y)) (nk : ¬ Origin Q κ)
    (c : Cell Q e f τ κ ℓ u) (d : Cell Q e f τ κ ℓ' u') :
    ℓ=ℓ' ∧ u=u' := by
  obtain ⟨_,b⟩ := Contact.recover h.1 h.2
  have p := b.1.geometry.spine
  have ab : Abelian Q e f := dilation_order p b.1.geometry.anchor (Binary.analyse b).1.2
  obtain ⟨_,_,_,_,_,act⟩ := c.2
  obtain ⟨_,_,_,_,_,act'⟩ := d.2
  have nl := (factors p act nk).2
  obtain ⟨a,w,sq,ww,load⟩ := fourth p c
  obtain ⟨a',w',sq',ww',load'⟩ := fourth p d
  have ew := cancel_factor p.incidence.rays (factors p load nk).1 load load'
  have sa : SquareValue Q e f a := ⟨_,_,norm_square_fixed p c.1,sq⟩
  have sa' : SquareValue Q e f a' := ⟨_,_,norm_square_fixed p d.1,sq'⟩
  have ea := square_injective p ab sa sa' (p.product_nonzero nl nl sq) ww (ew.symm ▸ ww')
  have el := square_injective p ab c.1 d.1 nl sq (ea.symm ▸ sq')
  exact ⟨el,p.cancel_right nl act (el.symm ▸ act')⟩

/-- Common capacity N determines the complete energy E = N u. -/
theorem complete_energy (h : Contact.Test Q e f ∧ (¬ ∀ x y, Q x y)) (nk : ¬ Origin Q κ)
    (c : Cell Q e f τ κ ℓ u) (d : Cell Q e f τ κ ℓ' u')
    (load : Times Q e f N u E) (load' : Times Q e f N u' E') :
    ℓ=ℓ' ∧ u=u' ∧ E=E' := by
  obtain ⟨_,b⟩ := Contact.recover h.1 h.2
  obtain ⟨el,eu⟩ := unique h nk c d
  exact ⟨el,eu,b.1.geometry.spine.incidence.rays.single load (eu.symm ▸ load')⟩

/-- Rescaling density by α preserves the cell exactly iff α is the
    multiplicative unit of the chart. -/
theorem invariant_iff (h : Contact.Test Q e f ∧ (¬ ∀ x y, Q x y)) (nk : ¬ Origin Q κ)
    (c : Cell Q e f τ κ ℓ u) (scale : Times Q e f α τ τ') :
    Cell Q e f τ' κ ℓ u ↔ α=e := by
  obtain ⟨_,b⟩ := Contact.recover h.1 h.2
  have p := b.1.geometry.spine
  have unit := p.unit_left (product_axes scale).2
  constructor
  · intro d
    obtain ⟨_,_,sq,ww,prod⟩ := fourth p c
    obtain ⟨_,_,sq',ww',prod'⟩ := fourth p d
    obtain rfl := p.incidence.rays.single sq sq'
    obtain rfl := p.incidence.rays.single ww ww'
    obtain ⟨nt,nw⟩ := factors p prod nk
    have eq := p.cancel_right nw prod' prod
    exact p.cancel_right nt (eq ▸ scale) unit
  rintro rfl
  exact p.incidence.rays.single unit scale ▸ c

/-- For two calibrations with the same κ, return of the length alone is
    equivalent to unit density scaling. Energy return is then forced. -/
theorem length_return (h : Contact.Test Q e f ∧ (¬ ∀ x y, Q x y)) (nk : ¬ Origin Q κ)
    (c : Cell Q e f τ κ ℓ u) (d : Cell Q e f τ' κ ℓ' u')
    (scale : Times Q e f α τ τ') : ℓ=ℓ' ↔ α=e := by
  obtain ⟨_,b⟩ := Contact.recover h.1 h.2
  have p := b.1.geometry.spine
  constructor
  · rintro rfl
    obtain ⟨_,_,_,_,_,act⟩ := c.2
    obtain ⟨_,_,_,_,_,act'⟩ := d.2
    have eq := p.cancel_right (factors p act nk).2 act' act
    exact (invariant_iff h nk c scale).mp (eq ▸ d)
  intro eq
  exact (unique h nk ((invariant_iff h nk c scale).mpr eq) d).1

/-- A nonnegative fourth root is also sufficient. This is an existence
    criterion within the recovered chart, without postulating completeness. -/
theorem exists_iff (h : Contact.Test Q e f ∧ (¬ ∀ x y, Q x y)) :
    (∃ ℓ u, Cell Q e f τ κ ℓ u) ↔
    ∃ ℓ a w, SquareValue Q e f ℓ ∧ Times Q e f ℓ ℓ a ∧
      Times Q e f a a w ∧ Times Q e f τ w κ := by
  obtain ⟨_,b⟩ := Contact.recover h.1 h.2
  have p := b.1.geometry.spine
  constructor
  · rintro ⟨ℓ,u,c⟩
    obtain ⟨a,w,sq,ww,load⟩ := fourth p c
    exact ⟨ℓ,a,w,c.1,sq,ww,load⟩
  rintro ⟨ℓ,a,w,sl,sq,ww,load⟩
  obtain ⟨v,cube⟩ := p.product (product_axis sq) (product_axes sq).1
  obtain ⟨u,cell⟩ := p.product (product_axes load).1 (product_axis cube)
  exact ⟨ℓ,u,sl,a,v,sq,cube,cell,p.associate cell (p.associate cube sq ww) load⟩

/-- Without an independent density every positive length is possible.
    For positive κ both the energy and the fitted density are positive. -/
theorem free_length (h : Contact.Test Q e f ∧ (¬ ∀ x y, Q x y))
    (sk : SquareValue Q e f κ) (nk : ¬ Origin Q κ)
    (sl : SquareValue Q e f ℓ) (nl : ¬ Origin Q ℓ) :
    ∃ τ u, Cell Q e f τ κ ℓ u ∧ SquareValue Q e f τ ∧ (¬ Origin Q τ) ∧
      SquareValue Q e f u ∧ (¬ Origin Q u) := by
  obtain ⟨_,b⟩ := Contact.recover h.1 h.2
  have p := b.1.geometry.spine
  have ab : Abelian Q e f := dilation_order p b.1.geometry.anchor (Binary.analyse b).1.2
  have cent : NormsCentral Q e f := unit_central ab
  have rl := (norm_square_fixed p sl).1
  obtain ⟨u,ru,act,_⟩ := p.divide_right rl nl (norm_square_fixed p sk).1
  have nu := (factors p act nk).1
  have su := square_remove p cent sl nl (ab act) sk
  obtain ⟨a,sq⟩ := p.product rl rl
  obtain ⟨v,cube⟩ := p.product (product_axis sq) rl
  have nv := p.product_nonzero (p.product_nonzero nl nl sq) nl cube
  have sv := square_product p cent (square_product p cent sl sl sq) sl cube
  obtain ⟨τ,_,load,_⟩ := p.divide_right (product_axis cube) nv ru
  exact ⟨τ,u,⟨sl,a,v,sq,cube,load,act⟩,square_remove p cent sv nv (ab load) su,
    (factors p load nu).1,su,nu⟩

/-- The free-density alternative is genuine. At the same positive κ and
    nonzero capacity, lengths one and two give different densities,
    different cell energies and different complete energies. -/
theorem two_scales (h : Contact.Test Q e f ∧ (¬ ∀ x y, Q x y))
    (sk : SquareValue Q e f κ) (nk : ¬ Origin Q κ)
    (rn : Radial Q e N) (nn : ¬ Origin Q N) :
    ∃ t τ τ' u u' E E', Plus Q e f e e t ∧
      Cell Q e f τ κ e u ∧ Cell Q e f τ' κ t u' ∧
      Times Q e f N u E ∧ Times Q e f N u' E' ∧
      Plus Q e f u' u' u ∧ Plus Q e f E' E' E ∧
      e≠t ∧ τ≠τ' ∧ u≠u' ∧ E≠E' := by
  obtain ⟨_,b⟩ := Contact.recover h.1 h.2
  have p := b.1.geometry.spine
  have m := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨t,dbl⟩ := m.sum_exists p.origin re re
  have ne : e≠t := by
    intro eq
    subst t
    exact p.unit ((m.cancel p.origin (m.plus_zero re p.origin) dbl) ▸ p.origin)
  have se := unit_square p
  have st := square_sum p b.1.geometry.anchor se se dbl
  have nt := norm_sum_live p se se p.unit dbl
  obtain ⟨τ,u,c,_,_,su,nu⟩ := free_length h sk nk se p.unit
  obtain ⟨τ',u',d,_,_,su',_⟩ := free_length h sk nk st nt
  obtain ⟨E,load⟩ := p.product rn (norm_square_fixed p su).1
  obtain ⟨E',load'⟩ := p.product rn (norm_square_fixed p su').1
  have nd : τ≠τ' := by
    intro eq
    subst τ'
    exact ne (unique h nk c d).1
  obtain ⟨_,_,_,_,_,act⟩ := c.2
  obtain ⟨_,_,_,_,_,act'⟩ := d.2
  have diff : u≠u' := by
    intro eq
    subst u'
    exact ne (cancel_factor p.incidence.rays nu act act')
  have uk := p.incidence.rays.single act (p.unit_right (product_axes act).1)
  have one := p.unit_right (product_axes act').1
  have half : Plus Q e f u' u' u := uk ▸ p.left_dist dbl one one act'
  refine ⟨t,τ,τ',u,u',E,E',dbl,c,d,load,load',half,p.left_dist half load' load' load,ne,nd,diff,?_⟩
  intro eq
  subst E'
  exact diff (cancel_factor p.incidence.rays nn load load')

#print axioms Cell
#print axioms factors
#print axioms square_injective
#print axioms fourth
#print axioms unique
#print axioms complete_energy
#print axioms invariant_iff
#print axioms length_return
#print axioms exists_iff
#print axioms free_length
#print axioms two_scales
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Thermal
