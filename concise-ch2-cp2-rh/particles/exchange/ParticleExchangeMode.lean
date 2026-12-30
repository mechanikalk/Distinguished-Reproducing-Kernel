import ParticleIntertwine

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

variable {D₁ D₂ U₃ D₃ : X}

/-- Look only at actual readings before and after the adjacent
    exchange. An input must be visible somewhere and a common gain
    must be witnessed on each attained order. -/
def ExchangeMode (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (U₁ D₁ U₂ D₂ U₃ D₃ l I J N W : X) : Prop :=
  Aligned Q e I ∧ Aligned Q e J ∧ Aligned Q e N ∧ Aligned Q e W ∧
    (∃ x u q s m B C D y, DegreeRow Q e o K x u q s m B C D ∧
      Blend Q e o m B C D I J N W y ∧ ¬ SameRow Q y o) ∧
    ∃ A E F G, ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ I J N W A E F G ∧
      ∀ u, SectionOrder Q e o K u → ∃ x q s m B C D y z, DegreeRow Q e o K x u q s m B C D ∧
        Blend Q e o m B C D I J N W y ∧ Blend Q e o m B C D A E F G z ∧ am_mul Q e o l y z

theorem particle_blend_move (w : rw_marked Q e o f M D₀ P)
    (read : Blend Q e o m B C D I J N W z)
    (eq : SameRow Q I A ∧ SameRow Q J E ∧ SameRow Q N F ∧ SameRow Q W G) :
    Blend Q e o m B C D A E F G z := by
  obtain ⟨_,_,_,_,_,_,mi,bj,cn,dw,ik,jl,rs⟩ := read
  exact ⟨_,_,_,_,_,_,am_move w mi am_refl eq.1 am_refl,am_move w bj am_refl eq.2.1 am_refl,
    am_move w cn am_refl eq.2.2.1 am_refl,am_move w dw am_refl eq.2.2.2 am_refl,ik,jl,rs⟩

/-- For any output produced in the polynomial coordinates, recover
    exactly the full set of outputs in measured coordinates. -/
theorem particle_exchange_output (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W)
    (input : DegreeCoordinates Q e o h p a b c d I J N W)
    (action : FluxAction Q e o e g r t k a b c d A E F G)
    (output : DegreeCoordinates Q e o h p A E F G X₁ X₂ A₁ A₂) :
    ExchangeAction Q e o U t U k k t I J N W i j n m ↔
      SameRow Q i X₁ ∧ SameRow Q j X₂ ∧ SameRow Q n A₁ ∧ SameRow Q m A₂ := by
  have rr := ad_axis w rt
  have rt' := an_sum_axis w rr am_unit three
  have rk := an_sum_axis w rt' am_unit four
  have ru := am_closed w rt rt'
  obtain ⟨_,_,_,_,_,_,_,_,_,uniq⟩ := particle_exchange w ru rt' ru rk rk rt' ri rj rn rw
  obtain ⟨x,y,z,s⟩ := (uniq _ _ _ _).mp
    (particle_intertwine w two three four third twice neg rt input action output)
  constructor
  · intro act
    obtain ⟨a',b',c',d'⟩ := (uniq _ _ _ _).mp act
    exact ⟨am_trans a' (am_rev x),am_trans b' (am_rev y),am_trans c' (am_rev z),am_trans d' (am_rev s)⟩
  rintro ⟨a',b',c',d'⟩
  exact (uniq _ _ _ _).mpr ⟨am_trans a' x,am_trans b' y,am_trans c' z,am_trans d' s⟩

/-- The live comparisons agree in both directions. Neither
    definition mentions the other's rule for producing outputs. -/
theorem particle_exchange_mode (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W)
    (input : DegreeCoordinates Q e o h p a b c d I J N W) :
    ExchangeMode Q e o K U t U k k t l I J N W ↔ RadialMode Q e o K e g r t k l a b c d := by
  have read := particle_basis_at w kc lp two three third twice ra rb rc rd input
  have rh := ad_axis w (am_reverse w third)
  have rp := an_sum_axis w rh rh twice
  constructor
  · rintro ⟨_,_,_,_,⟨x,u,q,s,m,B,C,D,y,row,live,ny⟩,i,j,n,v,act,all⟩
    have rg := az_diff_axis w am_unit (am_null w) neg
    obtain ⟨A,E,F,G,flow,rA,rE,rF,rG,_⟩ := particle_action w two three four am_unit rg ra rb rc rd
    obtain ⟨_,_,_,_,_,_,_,_,out⟩ := particle_coordinates w rh rp rA rE rF rG
    have same := (particle_exchange_output w two three four third twice neg rt ri rj rn rw input flow out).mp act
    have observe := particle_basis_at w kc lp two three third twice rA rE rF rG out
    refine ⟨ra,rb,rc,rd,⟨x,u,q,s,m,B,C,D,y,row,(read _ _ _ _ _ _ _ _ _ row).mp live,ny⟩,
      A,E,F,G,rA,rE,rF,rG,flow,?_⟩
    intro a' order
    obtain ⟨_,_,_,_,_,_,_,_,_,hit,left,right,gain⟩ := all a' order
    exact ⟨_,_,_,_,_,_,_,_,_,hit,(read _ _ _ _ _ _ _ _ _ hit).mp left,
      (observe _ _ _ _ _ _ _ _ _ hit).mp (particle_blend_move w right same),gain⟩
  rintro ⟨_,_,_,_,⟨x,u,q,s,m,B,C,D,y,row,live,ny⟩,A,E,F,G,rA,rE,rF,rG,flow,all⟩
  obtain ⟨_,_,_,_,_,_,_,_,out⟩ := particle_coordinates w rh rp rA rE rF rG
  have observe := particle_basis_at w kc lp two three third twice rA rE rF rG out
  refine ⟨ri,rj,rn,rw,⟨x,u,q,s,m,B,C,D,y,row,(read _ _ _ _ _ _ _ _ _ row).mpr live,ny⟩,
    _,_,_,_,particle_intertwine w two three four third twice neg rt input flow out,?_⟩
  intro a' order
  obtain ⟨_,_,_,_,_,_,_,_,_,hit,left,right,gain⟩ := all a' order
  exact ⟨_,_,_,_,_,_,_,_,_,hit,(read _ _ _ _ _ _ _ _ _ hit).mpr left,
    (observe _ _ _ _ _ _ _ _ _ hit).mpr right,gain⟩

#print axioms ExchangeMode
#print axioms particle_blend_move
#print axioms particle_exchange_output
#print axioms particle_exchange_mode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
