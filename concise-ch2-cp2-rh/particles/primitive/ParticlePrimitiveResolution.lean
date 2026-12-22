import ParticlePrimitiveSum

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

/-- The test over all readings already forces the two labels. Assemble
    arbitrary simultaneous readings in a temporary frame. Preservation
    of pairings makes the assembly onto, so both probes have preimages. -/
theorem particle_resolution_labels (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    PairResolution Q e o F' G' ↔
    ∃ u v, PlaneFrame Q e o e u v ∧
      (∀ x a, F' x a ↔ ap_value Q e o x u a) ∧ (∀ x a, G' x a ↔ ap_value Q e o x v a) := by
  refine ⟨?_,particle_frame_resolves w⟩
  rintro ⟨left,right,test⟩
  have basis := particle_primitive_basis w
  let R := fun x y => ∃ a b, F' x a ∧ G' x b ∧ FrameSum Q e o e f a b y
  have make : ∀ x a b, F' x a → G' x b →
      ∃ y, R x y ∧ ap_value Q e o y e a ∧ ap_value Q e o y f b := by
    intro x a b fa gb
    obtain ⟨_,_,_,_,_,_,_,ap,bq,_⟩ := test x x a b a b fa gb fa gb
    obtain ⟨y,sum⟩ := frame_sum_total w (ad_axis w ap) (ad_axis w bq) e f
    exact ⟨y,⟨a,b,fa,gb,sum⟩,particle_frame_coeff w basis sum⟩
  have act : TableAction K R := by
    apply hs_pair_to_action w kc lp
    · intro x
      obtain ⟨a,fa⟩ := left.1 x
      obtain ⟨b,gb⟩ := right.1 x
      obtain ⟨y,xy,_⟩ := make x a b fa gb
      exact ⟨y,xy⟩
    · rintro x y z ⟨a,b,fa,gb,p,q,ap,bq,pq⟩ yz
      exact ⟨a,b,fa,gb,p,q,ap,bq,(ag_rows w am_refl am_refl yz).mp pq⟩
    rintro x y u v k ⟨a,b,fa,gb,xu⟩ ⟨c,d,fc,gd,yv⟩ xy
    obtain ⟨_,_,_,_,_,ci,dj,ai,bj,pq,hit⟩ := test x y a b c d fa gb fc gd
    exact ap_compat w (particle_frame_comparison w basis xu yv ci dj ai bj pq)
      am_refl am_refl (ap_unique w hit xy)
  obtain ⟨u,ue⟩ := act.onto e
  obtain ⟨v,vf⟩ := act.onto f
  have first := particle_primitive_move w kc lp act ue
  have second := particle_primitive_move w kc lp act vf
  have resolve : ∀ x a b, F' x a → G' x b →
      ap_value Q e o x u a ∧ ap_value Q e o x v b := by
    intro x a b fa gb
    obtain ⟨y,xy,ye,yf⟩ := make x a b fa gb
    exact ⟨(first _ _ xy _).mpr ye,(second _ _ xy _).mpr yf⟩
  refine ⟨u,v,⟨basis.1,(first _ _ ue e).mpr basis.2.1,(second _ _ vf e).mpr basis.2.2.1,
    (second _ _ ue o).mpr basis.2.2.2⟩,?_,?_⟩
  · intro x a
    obtain ⟨b,gb⟩ := right.1 x
    refine ⟨fun fa => (resolve x a b fa gb).1,?_⟩
    intro xu
    obtain ⟨c,fc⟩ := left.1 x
    exact left.2 x c a fc (ap_unique w (resolve x c b fc gb).1 xu)
  intro x b
  obtain ⟨a,fa⟩ := left.1 x
  refine ⟨fun gb => (resolve x a b fa gb).2,?_⟩
  intro xv
  obtain ⟨d,gd⟩ := right.1 x
  exact right.2 x d b gd (ap_unique w (resolve x a d fa gd).2 xv)

/-- A single output cannot suffice. Appending the identically blank
    output would give a resolution with a unit second label and a
    blank reading on that very label. -/
theorem particle_resolution_single (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ¬ ∃ F', OutputRows Q F' ∧ ∀ x y a b, F' x a → F' y b →
      ∃ c z, am_star Q e o b c ∧ am_mul Q e o a c z ∧ ap_value Q e o x y z := by
  rintro ⟨F',rows,test⟩
  let G := fun (_ b : X) => SameRow Q b o
  have pair : PairResolution Q e o F' G := by
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    refine ⟨rows,⟨fun _ => ⟨o,am_refl⟩,fun _ _ _ h eq => am_trans (am_rev eq) h⟩,?_⟩
    intro x y a b c d fa bo fc do'
    obtain ⟨i,z,ci,ai,xy⟩ := test x y a c fa fc
    exact ⟨i,o,z,o,z,ci,am_star_move w am_star_zero (am_rev do') am_refl,ai,
      am_move w am_zero_left (am_rev bo) am_refl am_refl,(zero z).2,xy⟩
  obtain ⟨_,v,basis,_,second⟩ := (particle_resolution_labels w kc lp).mp pair
  exact basis.1 ((second v e).mpr basis.2.2.1)

/-- Equivalence of the frame-free sum and the complete comparison on
    the compact table in any unit frame. -/
theorem particle_resolution_columns (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (basis : PlaneFrame Q e o e i j) :
    (∀ F' G', PairResolution Q e o F' G' ↔ hs_isometry K (JointReading Q e o i j F' G')) ∧
    ∀ F', (∃ G', PairResolution Q e o F' G') ↔ ∃ G', hs_isometry K (JointReading Q e o i j F' G') := by
  have resolution : ∀ F' G', PairResolution Q e o F' G' ↔
      hs_isometry K (JointReading Q e o i j F' G') :=
    fun _ _ => (particle_resolution_labels w kc lp).trans (particle_joint_labels w kc lp basis).symm
  refine ⟨resolution,?_⟩
  intro F'
  constructor
  · rintro ⟨G',ok⟩
    exact ⟨G',(resolution _ _).mp ok⟩
  rintro ⟨G',ok⟩
  exact ⟨G',(resolution _ _).mpr ok⟩

#print axioms particle_resolution_labels
#print axioms particle_resolution_single
#print axioms particle_resolution_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
