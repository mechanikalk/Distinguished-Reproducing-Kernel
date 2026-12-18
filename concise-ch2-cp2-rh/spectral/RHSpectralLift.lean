import RHSpectralEntry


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

theorem spectral_read (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (rb : Aligned Q e B.1) (sign : Bool) :
    ∃ t, GramRead Q e o sign H Y u₁ B t := by
  unfold GramRead
  refine index_total w sum ?_
  intro i hi
  obtain ⟨r,br⟩ := spectral_entry (B:=Y i) w sign rb (ry i hi)
  obtain ⟨t,mt,_⟩ := am_total w (ru i hi) r
  exact ⟨t,r,br,mt⟩

/-- A single vector A = sum conjugate(u_j) Y_j serves every probe B.
    Conjugating here puts the entries in the order N_ij u_j. -/
theorem spectral_lift (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (ru : ∀ i, I i → Aligned Q e (u₁ i)) (sign : Bool) :
    ∃ A : X × X, Aligned Q e A.1 ∧ ∀ B : X × X, Aligned Q e B.1 →
      ∀ t, GramRead Q e o sign H Y u₁ B t → GramEntry Q e o sign B A t := by
  refine sum (fun S F => (∀ i, S i → Aligned Q e (Y i).1) →
    (∀ i, S i → Aligned Q e (u₁ i)) →
    ∃ A : X × X, Aligned Q e A.1 ∧ ∀ B : X × X, Aligned Q e B.1 →
      ∀ t, GramRead Q e o sign F Y u₁ B t → GramEntry Q e o sign B A t) ?_ ?_ ry ru
  · refine fun _ _ => ⟨(o,o),am_null w,?_⟩
    intro B rb t h
    change t = o at h
    subst t
    obtain ⟨_,bb⟩ := spectral_entry (A:=B) (B:=B) w sign rb rb
    exact spectral_scale (C:=(o,o)) w bb am_star_zero am_zero_left am_zero_left am_zero_left
  intro S F i ih _ axes input
  obtain ⟨A,ra,read⟩ := ih (fun j hj => axes j (.inl hj)) (fun j hj => input j (.inl hj))
  obtain ⟨k,rk,uk,_⟩ := am_star_total w (input i (.inr rfl))
  obtain ⟨a,ka,_⟩ := am_total w rk (Y i).1
  obtain ⟨b,kb,_⟩ := am_total w rk (Y i).2
  obtain ⟨p,ap⟩ := (an_group w).reversible.toProbeSum.total A.1 a
  obtain ⟨q,bq⟩ := (an_group w).reversible.toProbeSum.total A.2 b
  refine ⟨(p,q),an_sum_axis w ra (am_closed w ka (axes i (.inr rfl))) ap,?_⟩
  rintro B rb t ⟨x,y,hx,⟨_,edge,m⟩,xy⟩
  exact spectral_add (C:=(a,b)) (U:=(p,q)) w (read B rb x hx)
    (spectral_scale (C:=(a,b)) w edge (am_star_rev w uk) ka kb m) ap bq xy

/-- Pass from relational entries to a named matrix whenever names
    are available. The matrix is Hermitian in both sign conventions. -/
theorem spectral_matrix (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (entry : ∀ i j, I i → I j → GramEntry Q e o sign (Y i) (Y j) (N i j)) :
    HermitianEntries Q e o I N ∧
    ∀ u v, IndexAction Q e o I H N u v ↔ ∀ i, I i → GramRead Q e o sign H Y u (Y i) (v i) := by
  refine ⟨fun i j hi hj => spectral_adjoint w (entry i j hi hj) (entry j i hj hi),?_⟩
  intro u v
  constructor
  · intro act i hi
    exact index_map sum (act i hi) (fun j _ hj m => ⟨N i j,entry i j hi hj,m⟩)
  intro act i hi
  refine index_map sum (act i hi) ?_
  rintro j _ hj ⟨a,ij,m⟩
  exact am_move w m am_refl (spectral_unique w ij (entry i j hi hj)) am_refl

#print axioms spectral_read
#print axioms spectral_lift
#print axioms spectral_matrix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
