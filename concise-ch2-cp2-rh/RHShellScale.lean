import RHShellRadius

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- The two signed diagonals always sum to twice the recovered unit. -/
theorem shell_sum (w : rw_marked Q e o f M D P)
    (plus : hs_pair Q e o true e x e x p) (minus : hs_pair Q e o false e x e x m)
    (two : IntrinsicSum Q e e t) : IntrinsicSum Q p m t := by
  obtain ⟨r,xx,_⟩ := ap_total w x x
  obtain ⟨pos,neg⟩ := shell_equations (p:=p) (m:=m) w xx
  exact an_swap w (az_rotate w (neg.mp minus) (an_swap w (pos.mp plus)) two)

/-- A common change of scale taking one full pair of signed form
    diagonals to another is the identity, including at the pole. -/
theorem shell_scale (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (plus : hs_pair Q e o true e x e x p) (minus : hs_pair Q e o false e x e x m)
    (plus' : hs_pair Q e o true e y e y q) (minus' : hs_pair Q e o false e y e y n)
    (cp : am_mul Q e o c p q) (cm : am_mul Q e o c m n) :
    c = e ∧ p = q ∧ m = n := by
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨v,ct,_⟩ := am_total w (ad_axis w cp) t
  have vt := (an_group w).single (ag_distrib w (shell_sum w plus minus two) cp cm ct)
    (shell_sum w plus' minus' two)
  have rt := an_sum_axis w am_unit am_unit two
  have ce := (am_cancel w (ri_two_live w two) (aq_comm w ct rt) (am_one_right w rt)).mpr vt
  exact ⟨pin (.inl rfl) ce,
    pin (rw_exact pin (hs_axis w plus')) (am_congr w am_one_left cp (am_rev ce) am_refl),
    pin (rw_exact pin (hs_axis w minus')) (am_congr w am_one_left cm (am_rev ce) am_refl)⟩

/-- The two signed denominators coincide just on the origin row.
    This is the fixed locus of additive reversal of the squared radius. -/
theorem shell_fixed (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (plus : hs_pair Q e o true e x e x p) (minus : hs_pair Q e o false e x e x m) :
    p = m ↔ SameRow Q x o := by
  obtain ⟨r,xx,_⟩ := ap_total w x x
  obtain ⟨pos,neg⟩ := shell_equations (p:=p) (m:=m) w xx
  have er := pos.mp plus
  have mr := neg.mp minus
  constructor
  · intro eq
    obtain ⟨v,rv⟩ := (an_group w).reversible.onto r o
    have same := (an_group w).cancel er (ro_back w mr rv) (by cases eq; exact am_refl)
    exact (ah_anisotropic w xx).mp ((an_fixed w rv).mp same)
  intro z
  have rz := (ah_anisotropic w xx).mpr z
  exact pin (rw_exact pin (hs_axis w minus))
    (am_rev (am_trans ((rc_add_zero w rz).mp mr) ((rc_add_zero w rz).mp er)))

/-- The unit diagonal detects the base point on either returned table. -/
theorem shell_unit (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (K x x e ↔ SameRow Q x o) ∧ (L x x e ↔ SameRow Q x o) := by
  have oo := ap_zero w o
  have base := ac_unit w oo
  have hit (xo : SameRow Q x o) := ac_unit w (ap_compat w oo (am_rev xo) (am_rev xo) am_refl)
  constructor
  · refine ⟨fun h => ?_,fun z => (k' x x e).mpr (hit z).1⟩
    have xx := hs_single_diagonal (x:=o) (u:=x) w (.inl k') ⟨e,(k' o o e).mpr base.1,h⟩ oo
    exact (ah_anisotropic w xx).mp am_refl
  refine ⟨fun h => ?_,fun z => (l' x x e).mpr (hit z).2⟩
  have xx := hs_single_diagonal (x:=o) (u:=x) w (.inr l') ⟨e,(l' o o e).mpr base.2,h⟩ oo
  exact (ah_anisotropic w xx).mp am_refl

def ShellLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  (∀ p, (∃ x, hs_pair Q e o true e x e x p) ↔
    ∃ r, IntrinsicSum Q e r p ∧ ro_real_square Q e o r) ∧
  (∀ m, (∃ x, rball Q e o x ∧ hs_pair Q e o false e x e x m) ↔
    ro_positive Q e o m ∧ ∃ r, IntrinsicSum Q m r e ∧ ro_real_square Q e o r) ∧
  (∀ x y p m q n c, hs_pair Q e o true e x e x p → hs_pair Q e o false e x e x m →
    hs_pair Q e o true e y e y q → hs_pair Q e o false e y e y n →
    am_mul Q e o c p q → am_mul Q e o c m n → c = e ∧ p = q ∧ m = n) ∧
  ∃ t, IntrinsicSum Q e e t ∧ ∀ x,
    (K x x e ↔ SameRow Q x o) ∧ (L x x e ↔ SameRow Q x o) ∧
    ∃ r p m a, ap_value Q e o x x r ∧ hs_pair Q e o true e x e x p ∧
      hs_pair Q e o false e x e x m ∧ IntrinsicSum Q e r p ∧ IntrinsicSum Q m r e ∧
      IntrinsicSum Q p m t ∧ (p = m ↔ SameRow Q x o) ∧ (SameRow Q m o ↔ SameRow Q r e) ∧
      ro_real_square Q e o a ∧ am_mul Q e o a a r ∧
      (∀ b, ro_real_square Q e o b → am_mul Q e o b b r → b = a) ∧
      (rball Q e o x → ∃ d l j u, IntrinsicSum Q a d e ∧ ro_positive Q e o d ∧
        am_mul Q e o a d l ∧ ro_real_square Q e o l ∧ IntrinsicSum Q d l m ∧
        am_mul Q e o d d j ∧ ro_real_square Q e o j ∧
        IntrinsicSum Q d d u ∧ IntrinsicSum Q m j u)

theorem shell_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : ShellLaws Q e o K L := by
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  refine ⟨fun _ => shell_compact_range w,fun _ => shell_ball_range w,
    fun _ _ _ _ _ _ _ => shell_scale w pin,t,two,?_⟩
  intro x
  obtain ⟨r,xx,_⟩ := ap_total w x x
  obtain ⟨p,plus⟩ := hs_total w true am_unit am_unit x x
  obtain ⟨m,minus⟩ := hs_total w false am_unit am_unit x x
  obtain ⟨pos,neg⟩ := shell_equations (p:=p) (m:=m) w xx
  obtain ⟨a,na,aa,unique⟩ := shell_radius w pin xx
  obtain ⟨ke,le⟩ := shell_unit (x:=x) w k' l'
  exact ⟨ke,le,r,p,m,a,xx,plus,minus,pos.mp plus,neg.mp minus,shell_sum w plus minus two,
    shell_fixed w pin plus minus,shell_boundary w xx minus,na,aa,unique,
    fun bx => shell_squeeze w xx minus bx na aa⟩

#print axioms shell_sum
#print axioms shell_scale
#print axioms shell_fixed
#print axioms shell_unit
#print axioms ShellLaws
#print axioms shell_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
