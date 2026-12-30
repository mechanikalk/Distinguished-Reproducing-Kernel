import BZaProduct
import BZaLine
import BZaFourthBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {C' D' : X}

/-- For the translated cubic the leading coefficient is q.
    Write r = qh and k = A q³ t⁴. The remaining coefficients are
    3r, 3rh + k and (rh + k)h + B q⁴ t⁶. -/
def BZaOrbit (Q : X → X → Prop) (e o A B q h t C D E : X) : Prop :=
  ∃ r z j l m n a b f g k α β γ i,
    am_mul Q e o q h r ∧ IntrinsicSum Q r r z ∧ IntrinsicSum Q z r C ∧ am_mul Q e o C h j ∧
    hs_cube Q e o q l ∧ am_mul Q e o q l m ∧ am_mul Q e o A l a ∧ am_mul Q e o B m b ∧
    am_mul Q e o t t n ∧ am_mul Q e o n n f ∧ am_mul Q e o n f g ∧ am_mul Q e o a f k ∧
    IntrinsicSum Q j k D ∧ am_mul Q e o b g i ∧ am_mul Q e o r h α ∧
    IntrinsicSum Q α k β ∧ am_mul Q e o β h γ ∧ IntrinsicSum Q γ i E

/-- With q and h fixed, the linear coefficient is the same
    translated fourth power at every value of t. -/
theorem bza_orbit_at (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hq : rc_count Q e o q)
    (hh : rc_count Q e o h) (qh : am_mul Q e o q h r) (rr : IntrinsicSum Q r r z)
    (zr : IntrinsicSum Q z r C') (ch : am_mul Q e o C' h j)
    (ql : hs_cube Q e o q l) (Al : am_mul Q e o A l a) (ht : rc_count Q e o t) :
    ∃ D' E, Whole Q e o D' ∧ Whole Q e o E ∧
      BZaOrbit Q e o A B q h t C' D' E ∧ BZaFourth Q e o p j a t D' := by
  have add := (an_group w).reversible.toProbeSum.total
  have hr := count_mul w hq hh qh
  have hC := count_add w (count_add w hr hr rr) hr zr
  have hl := bp_whole_cube w (.inl hq) ql
  obtain ⟨m,qm,_⟩ := am_total w (cd_axis w hq) l
  obtain ⟨b,Bm,_⟩ := am_total w (am_star_axis w (whole_real w hB)) m
  have hb := whole_mul w hB (whole_mul w (.inl hq) hl qm) Bm
  obtain ⟨n,hn,tt⟩ := cd_mul w ht ht
  obtain ⟨f',hf,nn⟩ := cd_mul w hn hn
  obtain ⟨g,hg,nf⟩ := cd_mul w hn hf
  have ha := whole_mul w hA hl Al
  obtain ⟨k,af,_⟩ := am_total w (am_star_axis w (whole_real w ha)) f'
  have hk := whole_mul w ha (.inl hf) af
  obtain ⟨D',jk⟩ := add j k
  obtain ⟨i,bg,_⟩ := am_total w (am_star_axis w (whole_real w hb)) g
  obtain ⟨α,hα,rh⟩ := cd_mul w hr hh
  obtain ⟨β,ak⟩ := add α k
  have hβ := whole_add w (.inl hα) hk ak
  obtain ⟨γ,bh,_⟩ := am_total w (am_star_axis w (whole_real w hβ)) h
  obtain ⟨E,gi⟩ := add γ i
  exact ⟨D',E,whole_add w (.inl (count_mul w hC hh ch)) hk jk,
    whole_add w (whole_mul w hβ (.inl hh) bh) (whole_mul w hb (.inl hg) bg) gi,
    ⟨r,z,j,l,m,n,a,b,f',g,k,α,β,γ,i,qh,rr,zr,ch,ql,qm,Al,Bm,tt,nn,nf,af,jk,bg,rh,ak,bh,gi⟩,
    n,f',k,D',tt,nn,af,jk,bv_equal w hp am_refl⟩

#print axioms BZaOrbit
#print axioms bza_orbit_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
