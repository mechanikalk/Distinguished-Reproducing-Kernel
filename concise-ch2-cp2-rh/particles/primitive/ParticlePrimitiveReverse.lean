import ParticleContrastReturn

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

/-- A correspondence defined everywhere that reproduces both tables
    with the two inputs interchanged. No order, adjoint formula,
    orthogonality, choice of phase or partner is prescribed. -/
def ReverseReading (K L : X → X → X → Prop) (R' : X → X → Prop) : Prop :=
  (∀ x, ∃ y, R' x y) ∧
    ∀ {x y u v}, R' x u → R' y v → hs_match K L x y v u

theorem particle_reverse_pair (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (all : ∀ x, ∃ y, R' x y) :
    ReverseReading K L R' ↔
    ∀ {x y u v}, R' x u → R' y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a := by
  constructor
  · intro rev x y u v xu yv a
    have law : hs_reversal Q e o true (hs_extend Q e (am_star Q e o) R') := hs_table_reversal w kc lp all rev.2 true
    have au : hs_extend Q e (am_star Q e o) R' (o,x) (o,u) := ⟨am_null w,am_star_zero,xu⟩
    have bv : hs_extend Q e (am_star Q e o) R' (o,y) (o,v) := ⟨am_null w,am_star_zero,yv⟩
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    have lift {p q b : X} (h : ap_value Q e o p q b) :
        hs_form Q e o true (o,p) (o,q) b :=
      ⟨o,o,b,b,am_star_zero,am_zero_left,h,am_refl,(zero b).1⟩
    constructor
    · intro xy
      obtain ⟨b,vu,_⟩ := ap_total w v u
      exact ap_compat w vu am_refl am_refl (hs_unique w (lift vu) ((law au bv a).mp (lift xy)))
    intro vu
    obtain ⟨b,xy,_⟩ := ap_total w x y
    exact ap_compat w xy am_refl am_refl (hs_unique w (lift xy) ((law au bv a).mpr (lift vu)))
  intro flip
  refine ⟨all,?_⟩
  intro x y u v xu yv
  apply hs_match_of_cells w kc lp
  · intro z h
    obtain ⟨a,xy,shift⟩ := (kc _ _ _).mp h
    exact (kc _ _ _).mpr ⟨a,(flip xu yv a).mp xy,shift⟩
  intro z h
  obtain ⟨a,b,c,xy,rest⟩ := (lp _ _ _).mp h
  exact (lp _ _ _).mpr ⟨a,b,c,(flip xu yv a).mp xy,rest⟩

/-- The reversed action adds ordinarily and acts on each scalar
    through its recovered adjoint. -/
theorem particle_reverse_linear (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (rev : ReverseReading K L R') :
    (∀ {x y z u v p}, R' x u → R' y v → R' z p →
      IntrinsicSum Q x y z → IntrinsicSum Q u v p) ∧
    (∀ {x y u v a b}, R' x u → R' y v → am_star Q e o a b →
      am_mul Q e o a x y → am_mul Q e o b u v) := by
  have law : hs_reversal Q e o true (hs_extend Q e (am_star Q e o) R') := hs_table_reversal w kc lp rev.1 rev.2 true
  have all : hs_defined Q e (hs_extend Q e (am_star Q e o) R') := by
    apply hs_extend_total rev.1
    intro a ra
    obtain ⟨b,_,ab,_⟩ := am_star_total w ra
    exact ⟨b,ab⟩
  have rigid := hs_reversing_rigid w law all
  have lift {x y : X} (xy : R' x y) : hs_extend Q e (am_star Q e o) R' (o,x) (o,y) :=
    ⟨am_null w,am_star_zero,xy⟩
  constructor
  · intro x y z u v p xu yv zp xy
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    exact (rigid.2.2.1 (o,x) (o,y) (o,z) (o,u) (o,v) (o,p) (am_null w) (am_null w)
      (lift xu) (lift yv) (lift zp) (zero o).1 xy).2
  intro x y u v a b xu yv ab ax
  exact (rigid.2.2.2 (o,x) (o,y) (o,u) (o,v) a b (am_null w) (lift xu) (lift yv) ab
    ⟨am_zero_right w (am_star_axis w ab),ax⟩).2

/-- Simultaneously reading the common unit on both faces detects
    orthogonality. One face alone can have a cubic ambiguity. -/
theorem particle_unit_cells (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    K x u e ∧ L x u e ↔ ap_value Q e o x u o := by
  have base := ap_zero w o
  have one := ac_unit w base
  constructor
  · rintro ⟨left,right⟩
    exact hs_match_real w base am_star_zero
      ⟨⟨e,one.1,(kc _ _ _).mp left⟩,⟨e,one.2,(lp _ _ _).mp right⟩⟩
  intro xu
  exact ⟨(kc _ _ _).mpr (ac_unit w xu).1,(lp _ _ _).mpr (ac_unit w xu).2⟩

#print axioms ReverseReading
#print axioms particle_reverse_pair
#print axioms particle_reverse_linear
#print axioms particle_unit_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
