import TransportResults

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput

/-- Cubes use two applications of the recovered product. -/
def pz_cube (Q : X → X → Prop) (e o a : X) :=
  ∃ x y, am_mul Q e o x x y ∧ am_mul Q e o x y a

theorem pz_at (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ax : Aligned Q e x) : K x e a ↔ ac_shift Q e o x a := by
  apply Iff.trans (((tl_formula w).mp read).1 x e a)
  constructor
  · rintro ⟨u,h,v,r,s,m,n⟩
    exact ⟨v,r,(ag_rows w am_refl (ap_unique w h (ap_scalar w ax)) am_refl).mp s,m,n⟩
  exact fun h => ⟨x,ap_scalar w ax,h⟩

/-- All compact outputs are cubes, and every cube already occurs on
    the scalar axis of the unit column. -/
theorem pz_column (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L) :
    (∃ x, K x e a) ↔ pz_cube Q e o a := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨_,_,r,b,_,rr,rb⟩ := (((tl_formula w).mp read).1 x e a).mp h
    exact ⟨r,b,rr,rb⟩
  rintro ⟨r,b,rr,rb⟩
  obtain ⟨x,ax,xe,_⟩ := ah_subtract w (ad_axis w rr) am_unit
  exact ⟨x,(pz_at w read ax).mpr ⟨r,b,an_swap w xe,rr,rb⟩⟩

theorem pz_cube_axis (w : rw_marked Q e o f M D P) (h : pz_cube Q e o a) : Aligned Q e a := by
  obtain ⟨_,_,m,n⟩ := h
  exact am_closed w n (am_closed w m (ad_axis w m))

theorem pz_cube_one : pz_cube Q e o e := ⟨e,e,am_one_left,am_one_left⟩

theorem pz_cube_zero : pz_cube Q e o o := ⟨o,o,am_zero_left,am_zero_left⟩

theorem pz_cube_mul (w : rw_marked Q e o f M D P) (ha : pz_cube Q e o a)
    (hb : pz_cube Q e o b) (ab : am_mul Q e o a b c) : pz_cube Q e o c := by
  obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨t,de⟩ := (an_group w).reversible.total d e
  obtain ⟨x,_,xx,xa⟩ := ha
  obtain ⟨y,_,yy,yb⟩ := hb
  have px := rpow_succ (rpow_succ (rpow_one w (ad_axis w xx)) ee xx) de xa
  have py := rpow_succ (rpow_succ (rpow_one w (ad_axis w yy)) ee yy) de yb
  obtain ⟨z,xy,_⟩ := am_total w px.1 y
  have pz := (rpow_product w xy px py).mpr ab
  obtain ⟨u,zz,_⟩ := am_total w pz.1 z
  exact ⟨z,u,zz,(rpow_step w (rpow_succ (rpow_one w pz.1) ee zz) de).mp pz⟩

/-- Taking the reciprocal, including the prescribed value at zero,
    preserves cubes. No choice of a cube root function is involved. -/
theorem pz_cube_recip (w : rw_marked Q e o f M D P) (ha : pz_cube Q e o a)
    (ab : ac_recip Q e o a b) : pz_cube Q e o b := by
  obtain ⟨x,y,xx,xy⟩ := ha
  obtain ⟨p,xp⟩ := ac_recip_total w (ad_axis w xx)
  obtain ⟨q,yq⟩ := ac_recip_total w (am_closed w xx (ad_axis w xx))
  exact ⟨p,q,ta_recip_mul w xx xp xp yq,ta_recip_mul w xy xp yq ab⟩

theorem pz_partner_column (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) :
    (∃ x, L x e a) ↔ pz_cube Q e o a := by
  obtain ⟨k,l⟩ := (tl_formula w).mp read
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨_,_,_,_,_,⟨r,b,_,rr,rb⟩,g⟩ := (l x e a).mp h
    exact pz_cube_recip w ⟨r,b,rr,rb⟩ g
  intro ha
  obtain ⟨b,ab⟩ := ac_recip_total w (pz_cube_axis w ha)
  obtain ⟨y,hy⟩ := (pz_column w read).mpr (pz_cube_recip w ha ab)
  obtain ⟨x,_,xy⟩ := (an_group w).inverse y
  refine ⟨x,(l x e a).mpr ((ac_dual_iff w xy ((k y e b).mp hy)).mpr ?_)⟩
  rcases ab with ⟨ao,bo⟩|m
  · exact .inl ⟨bo,ao⟩
  exact .inr (am_reverse w m)

/-- Membership of the output range is tested on the same column.
    Here the transformation acts on values, with neither input moved. -/
def pz_scale (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (a : X) :=
  ∀ b c, am_mul Q e o a b c → (∃ x, K x e b) → ∃ y, K y e c

theorem pz_scale_test (w : rw_marked Q e o f M D P)
    (column : ∀ b, (∃ x, K x e b) ↔ pz_cube Q e o b)
    (ax : Aligned Q e a) : pz_scale Q e o K a ↔ pz_cube Q e o a := by
  constructor
  · intro h
    exact (column a).mp (h e a (am_one_right w ax) ((column e).mpr pz_cube_one))
  exact fun ha b c ab h => (column c).mpr (pz_cube_mul w ha ((column b).mp h) ab)

theorem pz_scale_iff (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ax : Aligned Q e a) :
    pz_scale Q e o K a ↔ pz_cube Q e o a :=
  pz_scale_test w (fun _ => pz_column w read) ax

theorem pz_partner_scale_iff (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ax : Aligned Q e a) :
    pz_scale Q e o L a ↔ pz_cube Q e o a :=
  pz_scale_test w (fun _ => pz_partner_column w read) ax

/-- Each nonzero cubic multiplier acts invertibly on column outputs.
    The same inverse works on both faces, including their zero entries. -/
theorem pz_scale_inverse (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ax : Aligned Q e a)
    (na : ¬ SameRow Q a o) :
    pz_scale Q e o K a ↔ ∃ i, am_mul Q e o a i e ∧ am_mul Q e o i a e ∧
      pz_scale Q e o K i ∧ pz_scale Q e o L i ∧
      ∀ b c, am_mul Q e o a b c →
        am_mul Q e o i c b ∧
        ((∃ x, K x e b) ↔ ∃ y, K y e c) ∧
        ((∃ x, L x e b) ↔ ∃ y, L y e c) := by
  constructor
  · intro k
    have ha := (pz_scale_iff w read ax).mp k
    have l := (pz_partner_scale_iff w read ax).mpr ha
    obtain ⟨i,ai,_,_,m,n,_⟩ := am_inverse w ax na
    have hi := pz_cube_recip w ha (Or.inr m)
    have ki := (pz_scale_iff w read ai).mpr hi
    have li := (pz_partner_scale_iff w read ai).mpr hi
    refine ⟨i,m,n,ki,li,?_⟩
    intro b c ab
    obtain ⟨d,ic,_⟩ := am_total w ai c
    have ib := am_move w ic am_refl am_refl (am_rev (am_assoc w n ab am_one_left ic))
    exact ⟨ib,⟨k b c ab,ki c b ib⟩,⟨l b c ab,li c b ib⟩⟩
  rintro ⟨_,_,_,_,_,h⟩ b c ab
  exact (h b c ab).2.1.mp

#print axioms pz_cube
#print axioms pz_at
#print axioms pz_column
#print axioms pz_cube_axis
#print axioms pz_cube_one
#print axioms pz_cube_zero
#print axioms pz_cube_mul
#print axioms pz_cube_recip
#print axioms pz_partner_column
#print axioms pz_scale
#print axioms pz_scale_test
#print axioms pz_scale_iff
#print axioms pz_partner_scale_iff
#print axioms pz_scale_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
