import ParticleFrame

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b h k r s t x y A B C D E F G : X}

/-- Store the two frame coordinates in the first two places. -/
def BlockOne (Q : X → X → Prop) (e o f x a b c d : X) : Prop :=
  FramePoint Q e o f x a b ∧ SameRow Q c o ∧ SameRow Q d o

/-- Read the three quadratic products with a blank fourth place. -/
def BlockTwo (Q : X → X → Prop) (e o f x A B C z : X) : Prop :=
  ∃ a b D E F G, FramePoint Q e o f x a b ∧ PlaneTerms Q e o a b A B C D E F G ∧ SameRow Q z o

/-- Read the four cubic products from the same frame. -/
def BlockThree (Q : X → X → Prop) (e o f x D E F G : X) : Prop :=
  ∃ a b A B C, FramePoint Q e o f x a b ∧ PlaneTerms Q e o a b A B C D E F G

/-- A single scaled point realizes both sets of scaled products. -/
theorem particle_blocks_scale (w : rw_marked Q e o f M D₀ P)
    (point : FramePoint Q e o f x a b) (terms : PlaneTerms Q e o a b A B C D E F G)
    (sx : am_mul Q e o s x y) (ss : am_mul Q e o s s h) (sh : am_mul Q e o s h k) :
    ∃ p q H I J N R S T, FramePoint Q e o f y p q ∧ PlaneTerms Q e o p q H I J N R S T ∧
      am_mul Q e o h A H ∧ am_mul Q e o h B I ∧ am_mul Q e o h C J ∧
      am_mul Q e o k D N ∧ am_mul Q e o k E R ∧ am_mul Q e o k F S ∧ am_mul Q e o k G T := by
  obtain ⟨aa,ab,bb,aA,bA,aC,bC⟩ := terms
  have rs := ad_axis w sx
  have rh := am_closed w ss rs
  have rk := am_closed w sh rh
  obtain ⟨p,sa,_⟩ := am_total w rs a
  obtain ⟨q,sb,_⟩ := am_total w rs b
  obtain ⟨H,hA,_⟩ := am_total w rh A
  obtain ⟨I,hB,_⟩ := am_total w rh B
  obtain ⟨J,hC,_⟩ := am_total w rh C
  obtain ⟨N,kD,_⟩ := am_total w rk D
  obtain ⟨R,kE,_⟩ := am_total w rk E
  obtain ⟨S,kF,_⟩ := am_total w rk F
  obtain ⟨T,kG,_⟩ := am_total w rk G
  exact ⟨p,q,H,I,J,N,R,S,T,particle_frame_scale w point sa sb sx,
    ⟨aq_quad w ss aa sa sa hA,aq_quad w ss ab sa sb hB,aq_quad w ss bb sb sb hC,
      aq_quad w sh aA sa hA kD,aq_quad w sh bA sb hA kE,
      aq_quad w sh aC sa hC kF,aq_quad w sh bC sb hC kG⟩,hA,hB,hC,kD,kE,kF,kG⟩

theorem particle_block_one (w : rw_marked Q e o f M D₀ P) :
    (∀ x, ∃ a b c d, BlockOne Q e o f x a b c d) ∧
    (∀ s x y a b c d u, am_mul Q e o s x y → BlockOne Q e o f x a b c d →
      rpow_at Q e o s e u → ∃ A B C D, BlockOne Q e o f y A B C D ∧
        am_mul Q e o u a A ∧ am_mul Q e o u b B ∧ am_mul Q e o u c C ∧ am_mul Q e o u d D) := by
  constructor
  · intro x
    obtain ⟨a,b,point⟩ := particle_frame_at w x
    exact ⟨a,b,o,o,point,am_refl,am_refl⟩
  rintro s x y a b c d u sx ⟨point,co,do'⟩ pow
  have rs := ad_axis w sx
  have su := rpow_congr w (rpow_one w rs) pow am_refl am_refl
  obtain ⟨A,sa,_⟩ := am_total w rs a
  obtain ⟨B,sb,_⟩ := am_total w rs b
  have uo := am_zero_right w (rpow_axis w pow)
  exact ⟨A,B,o,o,⟨particle_frame_scale w point sa sb sx,am_refl,am_refl⟩,
    am_move w sa su am_refl am_refl,am_move w sb su am_refl am_refl,
    am_move w uo am_refl (am_rev co) am_refl,am_move w uo am_refl (am_rev do') am_refl⟩

theorem particle_block_two (w : rw_marked Q e o f M D₀ P) (two : IntrinsicSum Q e e r) :
    (∀ x, ∃ a b c d, BlockTwo Q e o f x a b c d) ∧
    (∀ s x y a b c d u, am_mul Q e o s x y → BlockTwo Q e o f x a b c d →
      rpow_at Q e o s r u → ∃ A B C D, BlockTwo Q e o f y A B C D ∧
        am_mul Q e o u a A ∧ am_mul Q e o u b B ∧ am_mul Q e o u c C ∧ am_mul Q e o u d D) := by
  constructor
  · intro x
    obtain ⟨a,b,point⟩ := particle_frame_at w x
    obtain ⟨A,B,C,D,E,F,G,terms⟩ := particle_plane_terms w point.1 point.2.1
    exact ⟨A,B,C,o,a,b,D,E,F,G,point,terms,am_refl⟩
  rintro s x y A B C z u sx ⟨a,b,D,E,F,G,point,terms,zo⟩ pow
  have rs := ad_axis w sx
  obtain ⟨_,ss,_⟩ := am_total w rs s
  have square := rpow_succ (rpow_one w rs) two ss
  have ss' := am_move w ss am_refl am_refl (rpow_congr w square pow am_refl am_refl)
  obtain ⟨_,su,_⟩ := am_total w rs u
  obtain ⟨p,q,H,I,J,N,R,S,T,pt,scaled,hA,hB,hC,_⟩ := particle_blocks_scale w point terms sx ss' su
  exact ⟨H,I,J,o,⟨p,q,N,R,S,T,pt,scaled,am_refl⟩,hA,hB,hC,
    am_move w (am_zero_right w (rpow_axis w pow)) am_refl (am_rev zo) am_refl⟩

theorem particle_block_three (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    (∀ x, ∃ a b c d, BlockThree Q e o f x a b c d) ∧
    (∀ s x y a b c d u, am_mul Q e o s x y → BlockThree Q e o f x a b c d →
      rpow_at Q e o s t u → ∃ A B C D, BlockThree Q e o f y A B C D ∧
        am_mul Q e o u a A ∧ am_mul Q e o u b B ∧ am_mul Q e o u c C ∧ am_mul Q e o u d D) := by
  constructor
  · intro x
    obtain ⟨a,b,point⟩ := particle_frame_at w x
    obtain ⟨A,B,C,D,E,F,G,terms⟩ := particle_plane_terms w point.1 point.2.1
    exact ⟨D,E,F,G,a,b,A,B,C,point,terms⟩
  rintro s x y D E F G u sx ⟨a,b,A,B,C,point,terms⟩ pow
  have rs := ad_axis w sx
  obtain ⟨h,ss,_⟩ := am_total w rs s
  obtain ⟨_,sh,_⟩ := am_total w rs h
  have cube := rpow_succ (rpow_succ (rpow_one w rs) two ss) three sh
  have sh' := am_move w sh am_refl am_refl (rpow_congr w cube pow am_refl am_refl)
  obtain ⟨p,q,H,I,J,N,R,S,T,pt,scaled,_,_,_,kD,kE,kF,kG⟩ :=
    particle_blocks_scale w point terms sx ss sh'
  exact ⟨N,R,S,T,⟨p,q,H,I,J,pt,scaled⟩,kD,kE,kF,kG⟩

#print axioms BlockOne
#print axioms BlockTwo
#print axioms BlockThree
#print axioms particle_blocks_scale
#print axioms particle_block_one
#print axioms particle_block_two
#print axioms particle_block_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
