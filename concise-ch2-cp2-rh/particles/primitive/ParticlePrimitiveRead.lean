import ParticlePrimitiveOrbit
import ParticlePrimitiveLabel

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

/-- Match two arbitrary output tables against the two readings of a
    point in a frame. Existence, totality, linearity and invertibility
    of the correspondence are left open. -/
def JointReading (Q : X → X → Prop) (e o i j : X)
    (F' G' : X → X → Prop) (x y : X) : Prop :=
  (∀ a, F' x a ↔ ap_value Q e o y i a) ∧
  (∀ b, G' x b ↔ ap_value Q e o y j b)

theorem particle_primitive_basis (w : rw_marked Q e o f M D₀ P) :
    PlaneFrame Q e o e e f := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨am_one_live w,ap_scalar w am_unit,(ap_coordinates w (zero f).1 am_one_left (am_null w)).2,
    (ap_coordinates w (zero e).2 am_zero_left am_unit).2⟩

/-- The label of a primitive section is unique as a row. -/
theorem particle_label_unique (w : rw_marked Q e o f M D₀ P)
    (left : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (right : ∀ x a, F' x a ↔ ap_value Q e o x v a) :
    SameRow Q u v := by
  have same (x : X) : ∃ b, ap_value Q e o u x b ∧ ap_value Q e o v x b := by
    obtain ⟨a,xu,_⟩ := ap_total w x u
    obtain ⟨b,_,ab,_⟩ := am_star_total w xu.1
    exact ⟨b,ap_swap w xu ab,ap_swap w ((right x a).mp ((left x a).mpr xu)) ab⟩
  obtain ⟨_,ue,ve⟩ := same e
  obtain ⟨_,uf,vf⟩ := same f
  exact frame_separates w (particle_primitive_basis w) ue ve uf vf

/-- The output names in a matched pair are already saturated. -/
theorem particle_read_action (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    hs_isometry K (JointReading Q e o i j F' G') ↔
    TableAction K (JointReading Q e o i j F' G') := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  refine ⟨fun test => ?_,hs_isometry_of (hs_face_of sol).1⟩
  have act := hs_complete_action (hs_face_of sol).1 test
  refine hs_pair_to_action w kc lp test.1 ?_ ?_
  · intro x y z xy yz
    have step (a b : X) : ap_value Q e o y a b ↔ ap_value Q e o z a b :=
      ⟨fun h => ap_compat w h yz am_refl am_refl,fun h => ap_compat w h (am_rev yz) am_refl am_refl⟩
    exact ⟨fun a => (xy.1 a).trans (step i a),fun b => (xy.2 b).trans (step j b)⟩
  intro x y u v a xu yv hit
  exact (hs_action_linear w kc lp act).1 ⟨u,xu,am_refl⟩ ⟨v,yv,am_refl⟩ hit

/-- Recover both labels by taking the preimages of the two frame
    points. Conversely, a pair of orthonormal labels transports to
    every target frame and gives back the same comparisons. -/
theorem particle_joint_labels (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (basis : PlaneFrame Q e o e i j) :
    hs_isometry K (JointReading Q e o i j F' G') ↔
    ∃ u v, PlaneFrame Q e o e u v ∧
      (∀ x a, F' x a ↔ ap_value Q e o x u a) ∧ (∀ x a, G' x a ↔ ap_value Q e o x v a) := by
  constructor
  · intro iso
    have act := (particle_read_action w kc lp).mp iso
    obtain ⟨u,ui⟩ := act.onto i
    obtain ⟨v,vj⟩ := act.onto j
    have first := particle_primitive_move w kc lp act ui
    have second := particle_primitive_move w kc lp act vj
    refine ⟨u,v,⟨basis.1,(first _ _ ui e).mpr basis.2.1,(second _ _ vj e).mpr basis.2.2.1,
      (second _ _ ui o).mpr basis.2.2.2⟩,?_,?_⟩
    · intro x a
      obtain ⟨y,xy⟩ := act.total x
      exact (xy.1 a).trans (first x y xy a).symm
    intro x a
    obtain ⟨y,xy⟩ := act.total x
    exact (xy.2 a).trans (second x y xy a).symm
  rintro ⟨u,v,source,first,second⟩
  obtain ⟨R,kr,_,ui,vj⟩ := frame_action w kc lp source basis
  have lift : ∀ x y, R x y → JointReading Q e o i j F' G' x y := by
    intro x y xy
    exact ⟨fun a => (first x a).trans (particle_primitive_move w kc lp kr ui x y xy a),
      fun a => (second x a).trans (particle_primitive_move w kc lp kr vj x y xy a)⟩
  have back : ∀ x y z, JointReading Q e o i j F' G' x y → R x z → SameRow Q z y := by
    intro x y z xy xz
    obtain ⟨a,zi,_⟩ := ap_total w z i
    obtain ⟨b,zj,_⟩ := ap_total w z j
    have p := lift x z xz
    exact frame_separates w basis zi ((xy.1 a).mp ((p.1 a).mpr zi)) zj ((xy.2 b).mp ((p.2 b).mpr zj))
  apply (particle_read_action w kc lp).mpr
  apply hs_pair_to_action w kc lp
  · intro x
    obtain ⟨y,xy⟩ := kr.total x
    exact ⟨y,lift x y xy⟩
  · intro x y z xy yz
    have step (a b : X) : ap_value Q e o y a b ↔ ap_value Q e o z a b :=
      ⟨fun h => ap_compat w h yz am_refl am_refl,fun h => ap_compat w h (am_rev yz) am_refl am_refl⟩
    exact ⟨fun a => (xy.1 a).trans (step i a),fun b => (xy.2 b).trans (step j b)⟩
  intro x y s t a xs yt hit
  obtain ⟨p,xp⟩ := kr.total x
  obtain ⟨q,yq⟩ := kr.total y
  exact ap_compat w ((hs_action_linear w kc lp kr).1 xp yq hit) (back x s p xs xp) (back y t q yt yq) am_refl

#print axioms JointReading
#print axioms particle_primitive_basis
#print axioms particle_label_unique
#print axioms particle_read_action
#print axioms particle_joint_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
