import RHContactLawSolve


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
variable {A B C R S T U V W H G : X → X → Prop}

variable {A₁ A₂ A₃ U₁ U₂ U₃ Z₁ Z₂ : X × X × X}

/-- A₂.1 = l A₁.1 and A₂.2.1 = l A₁.2.1 + s.
    Then the two by two leading minor is A₁.1 s. -/
theorem contactlaw_second (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A₁) (hb : hp_axes Q e A₂)
    (nz : ¬ SameRow Q A₁.1 o) :
    ∃ l b s, am_mul Q e o l A₁.1 A₂.1 ∧ am_mul Q e o l A₁.2.1 b ∧
      IntrinsicSum Q b s A₂.2.1 ∧ Aligned Q e s ∧
      ∀ d, hp_minor Q e o A₁.1 A₁.2.1 A₂.1 A₂.2.1 d ↔ am_mul Q e o A₁.1 s d := by
  obtain ⟨l,la⟩ := ap_divide w ha.1 hb.1 nz
  obtain ⟨b,lb,_⟩ := am_total w (ad_axis w la) A₁.2.1
  obtain ⟨s,bs⟩ := (an_group w).reversible.onto b A₂.2.1
  obtain ⟨p,ap,_⟩ := am_total w ha.1 A₂.2.1
  obtain ⟨q,bq,_⟩ := am_total w ha.2.1 A₂.1
  have aq := contact_path w (aq_comm w la ha.1) lb (aq_comm w bq hb.1)
  have make {d : X} (ad : am_mul Q e o A₁.1 s d) :
      hp_minor Q e o A₁.1 A₁.2.1 A₂.1 A₂.2.1 d :=
    ⟨p,q,ap,bq,ag_distrib w bs aq ad ap⟩
  refine ⟨l,b,s,la,lb,bs,az_diff_axis w (am_closed w lb ha.2.1) hb.2.1 bs,?_⟩
  intro d
  refine ⟨?_,make⟩
  intro minor
  obtain ⟨_,ad,_⟩ := am_total w ha.1 s
  exact am_move w ad am_refl am_refl (hp_minor_unique w (make ad) minor)

/-- The last coordinate of a solution to [A₁ A₂ E₃] Z = A₃
    is the residual against the leading two-column block. Contract
    with the cofactor vector. The final determinant may be zero. -/
theorem contactlaw_third (w : rw_marked Q e o f M D P)
    (vol : hp_det Q e o A₁ A₂ (o,o,e) d) (hc : hp_axes Q e A₃)
    (hz : hp_axes Q e Z₁) (act : hp_mulVec Q e o A₁ A₂ (o,o,e) Z₁ A₃) :
    ∀ r, hp_det Q e o A₁ A₂ A₃ r ↔ am_mul Q e o d Z₁.2.2 r := by
  have rd := hp_det_axis w vol
  obtain ⟨ha,hb,_,N,ab,en⟩ := vol
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have make {r : X} (dr : am_mul Q e o d Z₁.2.2 r) : hp_det Q e o A₁ A₂ A₃ r := by
    have p : hp_dot Q e o Z₁ (o,o,d) r := ⟨o,o,r,r,am_zero_right w hz.1,
      am_zero_right w hz.2.1,aq_comm w dr hz.2.2,(zero r).1,(zero r).1⟩
    exact ⟨ha,hb,hc,N,ab,hp_contract w (hp_wedge_axes w hb ab) act
      (hp_dot_annul w ha ab) (hp_dot_annul_right w hb ab) en p⟩
  intro r
  refine ⟨?_,make⟩
  intro det
  obtain ⟨_,dr,_⟩ := am_total w rd Z₁.2.2
  exact am_move w dr am_refl am_refl (hp_det_unique w (make dr) det)

#print axioms contactlaw_second
#print axioms contactlaw_third
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
