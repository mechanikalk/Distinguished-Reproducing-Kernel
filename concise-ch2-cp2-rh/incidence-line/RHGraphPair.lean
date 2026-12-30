import RHIndexPair
import RHResidualLine
import RHPrimeProbe

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

/-- Compare (a,d x) with (b,d* y) by reading both faces in each slot.
    The four labels a,b,x,y can be arbitrary points. -/
def GraphPair (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (d a x b y t : X) : Prop :=
  ∃ c u v A B, am_star Q e o d c ∧ am_mul Q e o d x u ∧ am_mul Q e o c y v ∧
    hs_decode Q e K L a b A ∧ hs_decode Q e K L u v B ∧ IntrinsicSum Q A B t

/-- Evaluating the two adjoint slots produces d squared, including
    when d is zero. -/
theorem graph_pair_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (ab : ap_value Q e o a b A)
    (xy : ap_value Q e o x y m) (zm : am_mul Q e o z m B) :
    GraphPair Q e o K L d a x b y t ↔ IntrinsicSum Q A B t := by
  have read := fun {x y r : X} => hs_decode_pair (x:=x) (y:=y) (a:=r) w k' l' am_refl
  have rd := ad_axis w dd
  obtain ⟨r,dm,_⟩ := am_total w rd m
  obtain ⟨s,dr,_⟩ := am_total w rd r
  have db := am_move w dr am_refl am_refl
    (am_congr w (am_compose w dd dm dr) zm am_refl am_refl)
  have value : ∀ {c u v}, am_star Q e o d c → am_mul Q e o d x u →
      am_mul Q e o c y v → ap_value Q e o u v B :=
    fun dc du cv => aq_second w (ap_linear w xy du dm) (am_star_rev w dc) cv db
  constructor
  · rintro ⟨c,u,v,_,_,dc,du,cv,h,k,add⟩
    exact (ag_rows w (ap_unique w (read.mpr h) ab)
      (ap_unique w (read.mpr k) (value dc du cv)) am_refl).mp add
  intro add
  obtain ⟨c,rc,dc,_⟩ := am_star_total w rd
  obtain ⟨u,du,_⟩ := am_total w rd x
  obtain ⟨v,cv,_⟩ := am_total w rc y
  exact ⟨c,u,v,A,B,dc,du,cv,read.mp ab,read.mp (value dc du cv),add⟩

/-- The family R can be any relation between two finite tables of points.
    It need not be linear, single-valued, or closed under any operation.
    The witness must be a member, tested against every member. -/
def GraphNull (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (d : X) {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) : Prop :=
  ∃ φ ρ, R φ ρ ∧ (∃ i, I i ∧ ¬ SameRow Q (φ i) o) ∧
    ∀ ψ σ, R ψ σ → F (fun i => GraphPair Q e o K L d (ρ i) (φ i) (σ i) (ψ i)) o

/-- The two total diagonals are nonnegative, and the mass vanishes
    precisely when every included input row is blank. -/
theorem graph_diagonal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (idx : IndexSum Q o I F)
    (terms : F (fun i => GraphPair Q e o K L d (ρ i) (φ i) (ρ i) (φ i)) t) :
    ∃ A m B, ro_real_square Q e o A ∧ ro_real_square Q e o m ∧
      (SameRow Q m o ↔ ∀ i, I i → SameRow Q (φ i) o) ∧
      am_mul Q e o z m B ∧ IntrinsicSum Q A B t := by
  have grp := an_group w
  have rz := am_closed w dd (ad_axis w dd)
  refine idx (fun I F => ∀ t,
    F (fun i => GraphPair Q e o K L d (ρ i) (φ i) (ρ i) (φ i)) t →
      ∃ A m B, ro_real_square Q e o A ∧ ro_real_square Q e o m ∧
        (SameRow Q m o ↔ ∀ i, I i → SameRow Q (φ i) o) ∧
        am_mul Q e o z m B ∧ IntrinsicSum Q A B t) ?_ ?_ t terms
  · intro l h
    change l = o at h
    subst l
    exact ⟨o,o,o,ro_zero,ro_zero,⟨fun _ _ h => h.elim,fun _ => am_refl⟩,
      am_zero_right w rz,(grp.reversible.toProbeSum.zero (ra_origin w) o).1⟩
  rintro J G i ih _ t ⟨l,r,prev,last,add⟩
  obtain ⟨a,m,b,pa,pm,test,zm,ab⟩ := ih l prev
  obtain ⟨c,rr,_⟩ := ap_total w (ρ i) (ρ i)
  obtain ⟨n,ff,_⟩ := ap_total w (φ i) (φ i)
  obtain ⟨v,zn,_⟩ := am_total w rz n
  have cv := (graph_pair_iff w k' l' dd rr ff zn).mp last
  obtain ⟨A,ac⟩ := grp.reversible.toProbeSum.total a c
  obtain ⟨M',mn⟩ := grp.reversible.toProbeSum.total m n
  obtain ⟨B,zM,_⟩ := am_total w rz M'
  have pn := ro_diag w ff
  refine ⟨A,M',B,ro_add w pa (ro_diag w rr) ac,ro_add w pm pn mn,?_,zM,
    raq_medial w ab cv ac (ag_distrib w mn zm zn zM) add⟩
  constructor
  · intro h j hj
    have split := ro_proper w pm pn ((ag_rows w am_refl am_refl h).mp mn)
    rcases hj with old|rfl
    · exact test.mp split.1 j old
    exact (ah_anisotropic w ff).mp split.2
  intro all
  have mo := test.mpr (fun j hj => all j (.inl hj))
  have no := (ah_anisotropic w ff).mpr (all i (.inr rfl))
  exact grp.single ((ag_rows w mo no am_refl).mp mn)
    ((grp.reversible.toProbeSum.zero (ra_origin w) o).1)

#print axioms GraphPair
#print axioms graph_pair_iff
#print axioms GraphNull
#print axioms graph_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
