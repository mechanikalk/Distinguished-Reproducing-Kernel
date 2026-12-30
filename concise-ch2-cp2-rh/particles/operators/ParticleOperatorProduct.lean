import ParticleOperator

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A minimal family in which some section distinguishes a
    point from the origin with blank reading at the origin. -/
def VariableAtom (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (𝒮 : (X → X → Prop) → Prop) : Prop :=
  SharedAtom Q e o K L 𝒮 ∧ ∃ F' x y, 𝒮 F' ∧ F' o o ∧ F' x y ∧ ¬ SameRow Q y o

/-- Test multiplication at every evaluation. The three sections
    are separately required to exist in the span by the caller. -/
def SectionProduct (Q : X → X → Prop) (e o : X) (F' G' H' : X → X → Prop) : Prop :=
  ∀ x a b c, F' x a → G' x b → H' x c → am_mul Q e o a b c

/-- Does a live pointwise product of members of two variable
    minimal families occur in this family? Repeated factors count. -/
def ProductMember (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (𝒮 : (X → X → Prop) → Prop) : Prop :=
  ∃ 𝒜 𝓑 F' G' H' x y, VariableAtom Q e o K L 𝒜 ∧ VariableAtom Q e o K L 𝓑 ∧
    𝒜 F' ∧ 𝓑 G' ∧ 𝒮 H' ∧ H' x y ∧ (¬ SameRow Q y o) ∧ SectionProduct Q e o F' G' H'

/-- Derive the order of an existing product from the two scaling
    laws. Products of arbitrary sections need not be in the span. -/
theorem particle_product_power (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (left : PowerSpace Q e o K i F') (right : PowerSpace Q e o K j G')
    (sec : SectionSpan Q e o (fun _ => True) K H') (mul : SectionProduct Q e o F' G' H')
    (ij : IntrinsicSum Q i j n) : SectionPower Q e o H' n := by
  intro s x y c sx hc
  obtain ⟨a,fa⟩ := (particle_span w kc two three left.1 x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three right.1 x).1
  obtain ⟨d,hd⟩ := (particle_span w kc two three sec y).1
  obtain ⟨p,u,ip,pa,fu⟩ := left.2 _ _ _ _ sx fa
  obtain ⟨q,v,jq,qb,gv⟩ := right.2 _ _ _ _ sx gb
  have ab := mul _ _ _ _ fa gb hc
  have uv := mul _ _ _ _ fu gv hd
  obtain ⟨r,pq,_⟩ := am_total w (rpow_axis w ip) q
  obtain ⟨l,av,_⟩ := am_total w (ad_axis w ab) v
  have qc := particle_reassociate w qb (aq_comm w ab (particle_section_aligned w kc right.1 gb))
    (aq_comm w av (particle_section_aligned w kc right.1 gv))
  exact ⟨r,d,rpow_add w ip jq ij pq,am_compose w pq qc (particle_reassociate w pa av uv),hd⟩

/-- A blank value at the origin propagates everywhere at order zero. -/
theorem particle_variable_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (atom : VariableAtom Q e o K L 𝒮) :
    ∃ j, SectionOrder Q e o K j ∧ (¬ SameRow Q j o) ∧
      ∀ F', 𝒮 F' ↔ PowerSpace Q e o K j F' := by
  obtain ⟨j,order,same⟩ := (particle_atoms w kc lp two three four).mp atom.1
  refine ⟨j,order,?_,same⟩
  intro jo
  obtain ⟨F',x,y,mem,oo,fy,ny⟩ := atom.2
  obtain ⟨sec,pow⟩ := (same _).mp mem
  obtain ⟨_,_,gain,uy,fv⟩ := pow o x o y am_zero_left fy
  have ue := (rpow_zero_iff w (am_null w) jo).mp gain
  exact ny (am_trans (am_congr w am_one_left uy (am_rev ue) am_refl)
    (particle_section_single w kc two three sec fv oo))

/-- The two factor orders are positive counts. Their sum cannot
    be the unit. -/
theorem particle_linear_indivisible (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (same : ∀ F', 𝒮 F' ↔ PowerSpace Q e o K e F') : ¬ ProductMember Q e o K L 𝒮 := by
  rintro ⟨𝒜,𝓑,F',G',H',x,y,a,b,mem,mem',mem'',hit,ny,mul⟩
  obtain ⟨i,oi,ni,fi⟩ := particle_variable_order w kc lp two three four a
  obtain ⟨j,oj,nj,gj⟩ := particle_variable_order w kc lp two three four b
  have he := (same _).mp mem''
  obtain ⟨n,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have hn := particle_product_power w kc two three ((fi _).mp mem) ((gj _).mp mem') he.1 mul ij
  have en := particle_order_separate w kc two three he ⟨he.1,hn⟩ hit ny
  have ci := ((particle_order_range w kc two three four).mp oi).1
  have cj := ((particle_order_range w kc two three four).mp oj).1
  have lt := (roc_gap w ci (count_one w)).mpr
    ⟨j,cj,nj,(ag_rows w am_refl am_refl (am_rev en)).mp ij⟩
  rcases (particle_spectrum w kc two three).mp oi with io | ie | ir | it
  · exact ni io
  · exact ro_strict w lt ie
  · exact ro_strict w (ro_trans w (roc_next w two) (ro_lt_rows w lt ir am_refl)) am_refl
  exact ro_strict w (ro_trans w (ro_trans w (roc_next w two) (roc_next w three))
    (ro_lt_rows w lt it am_refl)) am_refl

#print axioms VariableAtom
#print axioms SectionProduct
#print axioms ProductMember
#print axioms particle_product_power
#print axioms particle_variable_order
#print axioms particle_linear_indivisible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
