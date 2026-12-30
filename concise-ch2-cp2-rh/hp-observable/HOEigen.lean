import HOScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {φ ψ ρ σ : (X → X → X) → X}
variable {A B C E G J N P' S : X × ((X → X → X) → X)}
variable {U V W Y Z : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))}
variable {l x' y' z' p' q' u' v' a' b' c' d' : X}

/-- Only observable test tables enter the eigen-equation. -/
def HOEigen (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (p h : X)
    (U V : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))) : Prop :=
  HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V ∧
    (∃ m, HTPair Q e o (HOSum Q o) U U m ∧ ¬ SameRow Q m o) ∧
    ∀ W, HOSpace Q e o (HOSum Q o) (HOEdge Q e o K L p) W → ∀ a b, HTPair Q e o (HOSum Q o) U W a →
      HTPair Q e o (HOSum Q o) V W b → am_mul Q e o h a b

theorem ho_mass (w : rw_marked Q e o f M D P)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) (rep : HORep Q e o r U x y)
    (uu : HTPair Q e o (HOSum Q o) U U m) :
    SameRow Q m o ↔ SameRow Q x o ∧ SameRow Q y o := by
  obtain ⟨a,b,c,xx,yy,qb,ac⟩ := ho_metric w pr pn en rep rep uu
  have pos := ho_positive w pr pn en
  constructor
  · intro blank
    have both := ro_proper w (ro_diag w xx) (ro_product w pos.1 (ro_diag w yy) qb)
      ((ag_rows w am_refl am_refl blank).mp ac)
    exact ⟨(ah_anisotropic w xx).mp both.1,
      (ah_anisotropic w yy).mp (((am_zero w qb).mp both.2).resolve_left pos.2)⟩
  rintro ⟨xo,yo⟩
  have ao := (ah_anisotropic w xx).mpr xo
  have co := (am_zero w qb).mpr (.inr ((ah_anisotropic w yy).mpr yo))
  exact am_trans (am_rev ((rc_add_zero w co).mp ac)) ao

theorem ho_cancel (w : rw_marked Q e o f M D P)
    (live : ¬ SameRow Q y o) (left : am_mul Q e o a y z) (right : am_mul Q e o b y z) :
    SameRow Q a b := by
  obtain ⟨m,yy,_⟩ := ap_total w y y
  obtain ⟨u,au,_⟩ := am_total w (ad_axis w left) m
  obtain ⟨v,bv,_⟩ := am_total w (ad_axis w right) m
  have nm := fun eq : SameRow Q m o => live ((ah_anisotropic w yy).mp eq)
  exact (am_cancel w nm (aq_comm w au yy.1) (aq_comm w bv yy.1)).mpr
    (ap_unique w (ap_linear w yy left au) (ap_linear w yy right bv))

/-- Every eigenstate has a live response coordinate y. It fixes
    the input coordinate as hy and forces the scalar square. -/
theorem ho_eigen (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) (rep : HORep Q e o r U x y) :
    HOEigen Q e o K L p h U V ↔
      HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V ∧ ¬ SameRow Q y o ∧
        am_mul Q e o h y x ∧ am_mul Q e o h h q := by
  constructor
  · rintro ⟨act,⟨m,uu,nm⟩,test⟩
    obtain ⟨z,t,two⟩ := (ho_space w k' l' pr).mp act.2.1
    obtain ⟨qy,tx⟩ := ho_law w k' l' pr pn en rep two (ho_symmetry w act)
    obtain ⟨a,vu⟩ := ht_pair_total w (ho_idx w) (ho_valid act.2.1) (ho_valid act.1)
    have rh := ad_axis w (test U act.1 m a uu vu)
    obtain ⟨hx,hy⟩ := ho_scaled w k' l' pr pn en rep two rh test
    have hy' := am_move w hy am_refl am_refl tx
    have ny : ¬ SameRow Q y o := fun yo =>
      nm ((ho_mass w pr pn en rep uu).mpr ⟨(am_zero w hy').mpr (.inr yo),yo⟩)
    obtain ⟨b,hh,_⟩ := am_total w rh h
    exact ⟨act,ny,hy',am_move w hh am_refl am_refl
      (ho_cancel w ny (am_compose w hh hy' hx) qy)⟩
  rintro ⟨act,ny,hy,hh⟩
  obtain ⟨z,t,two⟩ := (ho_space w k' l' pr).mp act.2.1
  obtain ⟨qy,tx⟩ := ho_law w k' l' pr pn en rep two (ho_symmetry w act)
  obtain ⟨v,hx,_⟩ := am_total w (ad_axis w hh) x
  have hz := am_move w hx am_refl am_refl (am_rev (am_assoc w hh hy qy hx))
  obtain ⟨m,uu⟩ := ht_pair_total w (ho_idx w) (ho_valid act.1) (ho_valid act.1)
  exact ⟨act,⟨m,uu,fun eq => ny (((ho_mass w pr pn en rep uu).mp eq).2)⟩,
    fun _ valid _ _ => ho_scale w rep two hz
      (am_move w hy am_refl am_refl (am_rev tx)) (ho_valid valid)⟩

theorem ho_live (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) :
    (∃ U V, HOEigen Q e o K L p h U V) ↔ am_mul Q e o h h q := by
  constructor
  · rintro ⟨U,V,ev⟩
    obtain ⟨x,y,rep⟩ := (ho_space w k' l' pr).mp ev.1.1
    exact ((ho_eigen w k' l' pr pn en rep).mp ev).2.2.2
  intro hh
  obtain ⟨U,rep⟩ := ho_present w k' l' pr h e
  obtain ⟨V,_,act,_⟩ := ho_total w k' l' pr pn en rep
  exact ⟨U,V,(ho_eigen w k' l' pr pn en rep).mpr
    ⟨act,am_one_live w,am_one_right w (ad_axis w hh),hh⟩⟩

#print axioms HOEigen
#print axioms ho_mass
#print axioms ho_cancel
#print axioms ho_eigen
#print axioms ho_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
