import SignedCollision

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Two positions have a common output on each of the ordered tables.
    This makes no demand on any other row. -/
def hs_match (K L : X → X → X → Prop) (x y u v : X) :=
  (∃ r, K x y r ∧ K u v r) ∧ (∃ s, L x y s ∧ L u v s)

theorem hs_shift_move (w : rw_marked Q e o f M D P)
    (h : ac_shift Q e o a r) (ab : SameRow Q a b) (rs : SameRow Q r s) :
    ac_shift Q e o b s := by
  obtain ⟨i,j,ei,ii,ij⟩ := h
  exact ⟨i,j,(ag_rows w am_refl ab am_refl).mp ei,ii,am_move w ij am_refl am_refl rs⟩

/-- The inverse extended by zero is involutive. Thus a common reciprocal
    cell gives a common cube even at a pole. -/
theorem hs_match_ambiguity (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v b) (h : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v) :
    SameRow Q a b ∨ (IntrinsicSum Q a b o ∧ am_mul Q e o a b n) := by
  obtain ⟨⟨r,⟨_,xx,ar⟩,_,uu,br⟩,_,⟨_,i,s,yy,ai,is',sp⟩,_,j,_,vv,bj,js,jp⟩ := h
  have eq := ac_recip_unique w (hs_inverse_flip w jp) (hs_inverse_flip w sp) am_refl
  exact hs_shift_ambiguity w two three xy.1
    ((ag_rows w (ap_unique w yy xy) am_refl am_refl).mp ai)
    ((ag_rows w (ap_unique w vv uv) am_refl am_refl).mp bj)
    (hs_shift_move w ar (ap_unique w xx xy) am_refl)
    (hs_shift_move w br (ap_unique w uu uv) am_refl) is' (hs_shift_move w js am_refl eq)

/-- A self-adjoint input cannot square to minus three. Only the first
    of the two readings has to be self-adjoint. -/
theorem hs_match_real (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (sa : am_star Q e o a a)
    (h : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v) : ap_value Q e o u v a := by
  have g := an_group w
  obtain ⟨t,two⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨n,three⟩ := g.reversible.toProbeSum.total t e
  obtain ⟨b,uv,_⟩ := ap_total w u v
  rcases hs_match_ambiguity w two three xy uv h with eq|⟨ab,mul⟩
  · exact ap_compat w uv am_refl am_refl (am_rev eq)
  obtain ⟨p,aa,_⟩ := am_total w xy.1 a
  have pn := ag_distrib w ab aa mul (am_zero_right w xy.1)
  have pos := ro_rise w (ro_add w (ro_unit w).1 (ro_unit w).1 two) (ro_unit w) three
  exact (pos.2 (ro_proper w ⟨a,sa,aa⟩ pos.1 pn).2).elim

/-- A second observation at twice the first argument removes the
    exceptional pair. An exceptional product would be both 3 and 4·3. -/
theorem hs_match_twice (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (xx : IntrinsicSum Q x x z) (uu : IntrinsicSum Q u u p)
    (h : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v) (k' : hs_match (ac_compact Q e o) (ac_partner Q e o) z y p v) :
    ap_value Q e o u v a := by
  have g := an_group w
  obtain ⟨t,two⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨n,three⟩ := g.reversible.toProbeSum.total t e
  have rt := an_sum_axis w am_unit am_unit two
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pn := ro_rise w pt.1 (ro_unit w) three
  obtain ⟨b,uv,_⟩ := ap_total w u v
  rcases hs_match_ambiguity w two three xy uv h with eq|⟨_,ab⟩
  · exact ap_compat w uv am_refl am_refl (am_rev eq)
  obtain ⟨_,ta,_⟩ := am_total w rt a
  obtain ⟨_,tb,_⟩ := am_total w rt b
  have zy := ap_add w xy xy xx (ad_right w g two am_one_left am_one_left ta)
  have pv := ap_add w uv uv uu (ad_right w g two am_one_left am_one_left tb)
  rcases hs_match_ambiguity w two three zy pv k' with eq|⟨_,dbl⟩
  · exact ap_compat w uv am_refl am_refl (am_rev ((am_cancel w pt.2 ta tb).mpr eq))
  obtain ⟨four,tt,_⟩ := am_total w rt t
  have rf := am_closed w tt rt
  obtain ⟨_,fn',_⟩ := am_total w rf n
  have eq := am_congr w dbl (aq_quad w tt ab ta tb fn') am_refl am_refl
  have rn := an_sum_axis w rt am_unit three
  have ef := (am_cancel w pn.2 (am_one_right w rn) (aq_comm w fn' rn)).mpr eq
  have tf : ro_less Q e o t four := ⟨t,pt,ad_right w g two am_one_left am_one_left tt⟩
  have et : ro_less Q e o e t := ⟨e,ro_unit w,two⟩
  exact (ro_strict w (ro_trans w et tf) ef).elim

#print axioms hs_match
#print axioms hs_shift_move
#print axioms hs_match_ambiguity
#print axioms hs_match_real
#print axioms hs_match_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
