import RHSpectralChain


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C U V W : X × X} {R S T Z : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {N : ι → ι → X} {u₁ u₂ u₃ u₄ : ι → X}

/-- Named row outputs give the same operator pairing on the label space. -/
theorem spectral_action (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (entry : ∀ i j, I i → I j → GramEntry Q e o sign (Y i) (Y j) (N i j))
    (act : IndexAction Q e o I H N u₁ u₂)
    (pair : IndexPair Q e o H u₂ u₃ x) : GramMixed Q e o sign H Y u₁ u₃ x := by
  have out := ((spectral_matrix w sum entry).2 _ _).mp act
  unfold IndexPair at pair
  unfold GramMixed
  refine index_map sum pair ?_
  rintro i _ hi ⟨b,st,m⟩
  exact ⟨u₂ i,b,out i hi,st,m⟩

/-- Named matrix eigenpairs and the row test coincide for any action
    output. This equality is independent of the names used for scalars. -/
theorem spectral_named (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (entry : ∀ i j, I i → I j → GramEntry Q e o sign (Y i) (Y j) (N i j))
    (act : IndexAction Q e o I H N u₁ u₂)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (nz : ¬ ∀ i, I i → SameRow Q (u₁ i) o) :
    GramEigen Q e o sign I H Y c u₁ ↔ ∀ i, I i → am_mul Q e o c (u₁ i) (u₂ i) := by
  have out := ((spectral_matrix w sum entry).2 _ _).mp act
  constructor
  · intro eig i hi
    obtain ⟨_,r,m⟩ := eig.2.2 i hi
    exact am_move w m am_refl am_refl (spectral_single w sum ry ru hi r (out i hi))
  exact fun p => ⟨ru,nz,fun i hi => ⟨u₂ i,out i hi,p i hi⟩⟩

/-- Undo the sign on an arbitrary homogeneous matrix entry. -/
theorem spectral_signed (w : rw_marked Q e o f M D P) :
    hs_form Q e o sign A B x ↔ ∃ r, GramEntry Q e o sign A B r ∧ hs_sign Q o sign r x := by
  constructor
  · intro h
    obtain ⟨r,s⟩ := hs_sign_total w sign x
    exact ⟨r,⟨x,h,s⟩,hs_reverse_sign w s⟩
  rintro ⟨_,⟨_,h,r⟩,s⟩
  have eq := hs_sign_unique w (hs_reverse_sign w r) s am_refl
  obtain ⟨i,u,v,t,bi,ai,xy,vt,ut⟩ := h
  exact ⟨i,u,v,t,bi,ai,xy,vt,(ag_rows w am_refl am_refl eq).mp ut⟩

/-- Both cubic graphs are read from the same Gram entries on which the
    finite spectral bounds hold. Negate the manuscript interior entry
    before taking its cube, then apply the original pole convention. -/
theorem spectral_faces (w : rw_marked Q e o f M D P) :
    (∀ x y z, PathCompact Q e x y z ↔
      PacketCubic Q e o (GramEntry Q e o true) (e,x) (e,y) z) ∧
    ∀ x y z, PathPartner Q e x y z ↔ ∃ r a t,
      GramEntry Q e o false (e,x) (e,y) r ∧ IntrinsicSum Q r a o ∧
      hs_cube Q e o a t ∧ ac_recip Q e o t z := by
  constructor
  · intro x y z
    apply ((incidence_compact w).trans (hs_compact w)).trans
    constructor
    · rintro ⟨r,h,cube⟩
      exact ⟨r,⟨r,h,am_refl⟩,cube⟩
    rintro ⟨r,h,cube⟩
    exact ⟨r,(spectral_signed (A:=(e,x)) (B:=(e,y)) (sign:=true) w).mpr ⟨r,h,am_refl⟩,cube⟩
  intro x y z
  apply ((incidence_partner w).trans (hs_partner w)).trans
  constructor
  · rintro ⟨a,t,h,cube,inv⟩
    obtain ⟨r,g,s⟩ := (spectral_signed (A:=(e,x)) (B:=(e,y)) (sign:=false) w).mp h
    exact ⟨r,a,t,g,s,cube,inv⟩
  rintro ⟨r,a,t,g,s,cube,inv⟩
  exact ⟨a,t,(spectral_signed (A:=(e,x)) (B:=(e,y)) (sign:=false) w).mpr ⟨r,g,s⟩,cube,inv⟩

#print axioms spectral_action
#print axioms spectral_named
#print axioms spectral_signed
#print axioms spectral_faces
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
