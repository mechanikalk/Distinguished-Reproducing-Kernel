import Init

/-!
Scalar multiplication from comparisons of movements on a directed relation.
Start with a blank o and a reference e. Read axis_product_iff for the test,
then axis_product_laws for its consequences. No off-axis witness or symmetry
of contact is needed. This file can be read and checked on its own.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidencePlane
variable {X : Type}

def Origin (P : X → X → Prop) (x : X) : Prop := ∀ y, ¬ P x y

def Radial (P : X → X → Prop) (x y : X) : Prop :=
  x=y ∨ ¬ ∃ z, P x z ∧ P y z

end Concise.NativeIncidencePlane

namespace Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b x y z u v t : X} {M N U V H J : X → X → Prop}

def SameRow (Q : X → X → Prop) (x y : X) := ∀ z, Q x z ↔ Q y z

namespace Profile.OrbitPlane

def Aligned (Q : X → X → Prop) (x y : X) :=
  ∃ z, Radial Q x z ∧ SameRow Q z y

namespace Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

def LineMotion (Q T : X → X → Prop) :=
  (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧
    ∀ {x y}, T x y → ∀ k, Aligned Q k x ↔ Aligned Q k y

theorem total_aligned_flip (h : Aligned Q x y) : Aligned Q y x := by
  obtain ⟨_,r,row⟩ := h
  rcases r with rfl|n
  · exact ⟨_,.inl rfl,fun t => (row t).symm⟩
  exact ⟨_,.inr (fun ⟨t,l,k⟩ => n ⟨t,k,(row t).mpr l⟩),fun _ => Iff.rfl⟩

def Chain (D M : X → X → Prop) (x z : X) := ∃ y, D x y ∧ M y z

namespace Joint

def pmv_pair (Q H J : X → X → Prop) :=
  LineMotion Q H ∧ LineMotion Q J ∧
  ∀ {x y u v}, H x u → J y v → Q x y → Q u v

def am_mul (Q : X → X → Prop) (e o a x y : X) :=
  (SameRow Q a o ∧ SameRow Q y o) ∨ ∃ H J, pmv_pair Q H J ∧ H e a ∧ H x y

theorem pmv_join (m : pmv_pair Q M N) (n : pmv_pair Q U V) :
    pmv_pair Q (Chain M U) (Chain N V) := by
  have move {C D : X → X → Prop} (c : LineMotion Q C) (d : LineMotion Q D) :
      LineMotion Q (Chain C D) := by
    refine ⟨?_,?_,fun ⟨_,l,r⟩ k => (c.2.2 l k).trans (d.2.2 r k)⟩
    · intro x
      obtain ⟨y,l⟩ := c.1 x
      obtain ⟨z,r⟩ := d.1 y
      exact ⟨z,y,l,r⟩
    intro z
    obtain ⟨y,r⟩ := d.2.1 z
    obtain ⟨x,l⟩ := c.2.1 y
    exact ⟨x,y,l,r⟩
  exact ⟨move m.1 n.1,move m.2.1 n.2.1,
    fun ⟨_,a,b⟩ ⟨_,c,d⟩ xy => n.2.2 b d (m.2.2 a c xy)⟩

theorem hs_exact_id (Q : X → X → Prop) : pmv_pair Q Eq Eq := by
  have line : LineMotion Q Eq :=
    ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩
  exact ⟨line,line,by rintro _ _ _ _ rfl rfl h; exact h⟩

theorem am_refl : SameRow Q x x := fun _ => Iff.rfl

theorem am_rev (r : SameRow Q x y) : SameRow Q y x := fun t => (r t).symm

theorem rw_align (r : Radial Q e a) : Aligned Q e a := ⟨a,r,fun _ => Iff.rfl⟩

theorem am_unit : Aligned Q e e := rw_align (.inl rfl)

theorem hs_col_blank (zero : Origin Q o) (x : X) : Aligned Q o x :=
  rw_align (.inr (fun ⟨t,ot,_⟩ => zero t ot))

/-- The blank is aligned with every name in either position. -/
theorem axis_zero (zero : Origin Q o) (x : X) : Aligned Q x o :=
  ⟨o,.inr (fun ⟨t,_,h⟩ => zero t h),am_refl⟩

/-- Uniqueness at the blank alone singles out its direction profile.
    Enlarge the identity just at the blank. Positive preservation permits
    this because there is no contact starting there. -/
theorem axis_blank (zero : Origin Q o)
    (single : ∀ H J, pmv_pair Q H J → ∀ p q, H o p → H o q → q=p) :
    ∀ y, (∀ k, Aligned Q k y) ↔ y=o := by
  intro y
  refine ⟨fun all => ?_,fun h => h.symm ▸ axis_zero zero⟩
  let R (a b : X) := a=b ∨ (a=o ∧ b=y)
  have p : pmv_pair Q R Eq := by
    refine ⟨⟨fun a => ⟨a,.inl rfl⟩,fun b => ⟨b,.inl rfl⟩,?_⟩,(hs_exact_id Q).2.1,?_⟩
    · intro a b ab k
      rcases ab with rfl|⟨rfl,rfl⟩
      · exact Iff.rfl
      exact ⟨fun _ => all k,fun _ => axis_zero zero k⟩
    intro a b u v au bv edge
    subst v
    rcases au with rfl|⟨eq,_⟩
    · exact edge
    exact (zero b (eq ▸ edge)).elim
  exact single R Eq p o y (.inl rfl) (.inr ⟨rfl,rfl⟩)

/-- If there is even one distinction anywhere, the reference cannot
    be aligned with every point. This does not choose an outside point. -/
theorem axis_direction (zero : Origin Q o)
    (single : ∀ y, (∀ k, Aligned Q k y) ↔ y=o)
    (access : ∀ a, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a) :
    (∀ y, Aligned Q e y) ↔ (∀ x, x=o) := by
  refine ⟨fun all x => ?_,fun collapse y => (collapse e).symm ▸ hs_col_blank zero y⟩
  have eo := (single e).mp fun y => total_aligned_flip (all y)
  apply (single x).mp
  rcases access x (all x) with same|⟨H,J,h,ex⟩
  · exact axis_zero (Q := Q) (o := x) (fun t hit => zero t ((same t).mpr hit))
  exact fun k => (h.1.2.2 ex k).mp (eo.symm ▸ axis_zero zero k)

/-- Reach each scalar once and compare two orders only at e and o.
    This is equivalent to a total single-valued commutative product on
    the axis. Even the converse uses no law of multiplication as input
    beyond the three properties on the right. -/
theorem axis_product_iff (zero : Origin Q o) :
    ((∀ a, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a) ∧
     (∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x u y v z, (x=e ∨ x=o) →
       H x u → A u y → A x v → H v z → z=y)) ↔
    ∀ a b, Aligned Q e a → Aligned Q e b → ∃ c, Aligned Q e c ∧
      (∀ z, am_mul Q e o a b z ↔ z=c) ∧ (∀ z, am_mul Q e o b a z ↔ z=c) := by
  constructor
  · rintro ⟨access,swap⟩
    have pin := axis_blank zero (fun H J h p q op oq =>
      swap H J Eq Eq h (hs_exact_id Q) o p p o q (.inr rfl) op rfl rfl oq)
    have fixed {H J : X → X → Prop} (h : pmv_pair Q H J) {u : X} (ou : H o u) : u=o :=
      (pin u).mp (fun k => (h.1.2.2 ou k).mp (axis_zero zero k))
    have blank {y : X} (same : SameRow Q y o) : y=o :=
      (pin y).mp (axis_zero (Q := Q) (o := y) (fun t hit => zero t ((same t).mp hit)))
    have reach {a b : X} (ea : Aligned Q e a) (eb : Aligned Q e b) :
        ∃ c, Aligned Q e c ∧ am_mul Q e o a b c := by
      rcases access a ea with za|⟨H,J,h,ha⟩
      · exact ⟨o,axis_zero zero e,.inl ⟨am_rev za,am_refl⟩⟩
      obtain ⟨c,bc⟩ := h.1.1 b
      exact ⟨c,(h.1.2.2 bc e).mp eb,.inr ⟨H,J,h,ha,bc⟩⟩
    have cross {a b c d : X} (m : am_mul Q e o a b c) (n : am_mul Q e o b a d) : d=c := by
      rcases m with ⟨a0,c0⟩|⟨H,J,h,ha,bc⟩
      · rcases n with ⟨_,d0⟩|⟨A,B,p,_,ad⟩
        · exact (blank d0).trans (blank c0).symm
        exact (fixed p (blank a0 ▸ ad)).trans (blank c0).symm
      rcases n with ⟨b0,d0⟩|⟨A,B,p,pb,ad⟩
      · exact (blank d0).trans (fixed h (blank b0 ▸ bc)).symm
      exact swap _ _ _ _ p h e b c a d (.inl rfl) pb bc ha ad
    intro a b ea eb
    obtain ⟨c,ec,m⟩ := reach ea eb
    obtain ⟨d,_,n⟩ := reach eb ea
    have eq := cross m n
    subst d
    refine ⟨c,ec,fun z => ⟨fun u => cross n u,?_⟩,fun z => ⟨fun u => cross m u,?_⟩⟩
    · rintro rfl
      exact m
    rintro rfl
    exact n
  intro product
  have image {H J : X → X → Prop} (h : pmv_pair Q H J) {a : X} (ea : H e a) :
      Aligned Q e a := (h.1.2.2 ea e).mp am_unit
  have fixed {H J : X → X → Prop} (h : pmv_pair Q H J) {a : X} (oa : H o a) : a=o := by
    obtain ⟨b,eb⟩ := h.1.1 e
    obtain ⟨c,_,l,r⟩ := product b o (image h eb) (axis_zero zero e)
    exact ((l a).mp (.inr ⟨H,J,h,eb,oa⟩)).trans ((r o).mp (.inl ⟨am_refl,am_refl⟩)).symm
  constructor
  · intro a ea
    obtain ⟨c,_,l,_⟩ := product a e ea am_unit
    rcases (l c).mpr rfl with ⟨ao,_⟩|⟨H,J,h,ha,_⟩
    · exact .inl (am_rev ao)
    exact .inr ⟨H,J,h,ha⟩
  intro H J A B h p x u y v z start xu uy xv vz
  rcases start with rfl|rfl
  · obtain ⟨c,_,l,r⟩ := product u v (image h xu) (image p xv)
    exact ((l z).mp (.inr ⟨H,J,h,xu,vz⟩)).trans ((r y).mp (.inr ⟨A,B,p,xv,uy⟩)).symm
  exact (fixed h (fixed p xv ▸ vz)).trans (fixed p (fixed h xu ▸ uy)).symm

/-- The same two tests yield identity, associativity, absence of zero
    divisors and inverse actions on the whole scalar axis. No decision
    about whether a given point is the blank is required. -/
theorem axis_product_laws (zero : Origin Q o)
    (access : ∀ a, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (swap : ∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x u y v z, (x=e ∨ x=o) →
      H x u → A u y → A x v → H v z → z=y) :
    (∀ y, (∀ k, Aligned Q k y) ↔ y=o) ∧
    (∀ a, Aligned Q e a → ∀ z, (am_mul Q e o e a z ↔ z=a) ∧ (am_mul Q e o a e z ↔ z=a)) ∧
    (∀ a b c, Aligned Q e a → Aligned Q e b → am_mul Q e o a b c → (c=o ↔ a=o ∨ b=o)) ∧
    (∀ a b x c y u v, Aligned Q e a → Aligned Q e b → Aligned Q e x →
      am_mul Q e o a b c → am_mul Q e o b x y →
        am_mul Q e o c x u → am_mul Q e o a y v → u=v) ∧
    ∀ a, Aligned Q e a → a ≠ o → ∃ b, Aligned Q e b ∧ b ≠ o ∧
      (∀ t, am_mul Q e o a t e ↔ t=b) ∧ (∀ t, am_mul Q e o t a e ↔ t=b) ∧
      ∀ x y, Aligned Q e x → Aligned Q e y → (am_mul Q e o a x y ↔ am_mul Q e o b y x) := by
  have product := (axis_product_iff (e := e) zero).mp ⟨access,swap⟩
  have pin := axis_blank zero (fun H J h p q op oq =>
    swap H J Eq Eq h (hs_exact_id Q) o p p o q (.inr rfl) op rfl rfl oq)
  have blank {y : X} (same : SameRow Q y o) : y=o :=
    (pin y).mp (axis_zero (Q := Q) (o := y) (fun t hit => zero t ((same t).mp hit)))
  have unique {a b c d : X} (ea : Aligned Q e a) (eb : Aligned Q e b)
      (m : am_mul Q e o a b c) (n : am_mul Q e o a b d) : c=d := by
    obtain ⟨_,_,l,_⟩ := product a b ea eb
    exact ((l c).mp m).trans ((l d).mp n).symm
  have unit (a : X) (ea : Aligned Q e a) (z : X) :
      (am_mul Q e o e a z ↔ z=a) ∧ (am_mul Q e o a e z ↔ z=a) := by
    obtain ⟨c,_,l,r⟩ := product e a am_unit ea
    have eq := (l a).mp (.inr ⟨Eq,Eq,hs_exact_id Q,rfl,rfl⟩)
    subst c
    exact ⟨l z,r z⟩
  have vanishes {a b c : X} (ea : Aligned Q e a) (eb : Aligned Q e b)
      (m : am_mul Q e o a b c) : c=o ↔ a=o ∨ b=o := by
    constructor
    · intro co
      rcases m with ⟨ao,_⟩|⟨H,J,h,_,bc⟩
      · exact .inl (blank ao)
      exact .inr ((pin b).mp fun k => (h.1.2.2 bc k).mpr (co.symm ▸ axis_zero zero k))
    obtain ⟨_,_,l,r⟩ := product a b ea eb
    rintro (ao|bo)
    · exact ((l c).mp m).trans ((l o).mp (.inl ⟨ao.symm ▸ am_refl,am_refl⟩)).symm
    exact ((l c).mp m).trans ((r o).mp (.inl ⟨bo.symm ▸ am_refl,am_refl⟩)).symm
  have assoc {a b x c y u v : X} (ea : Aligned Q e a) (eb : Aligned Q e b)
      (ex : Aligned Q e x) (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y)
      (cx : am_mul Q e o c x u) (ay : am_mul Q e o a y v) : u=v := by
    obtain ⟨_,ec,l,_⟩ := product a b ea eb
    obtain ⟨_,ey,r,_⟩ := product b x eb ex
    have ec' : Aligned Q e c := ((l c).mp ab).symm ▸ ec
    have ey' : Aligned Q e y := ((r y).mp bx).symm ▸ ey
    rcases ab with ⟨a0,c0⟩|⟨H,J,h,ha,bc⟩
    · exact ((vanishes ec' ex cx).mpr (.inl (blank c0))).trans
        ((vanishes ea ey' ay).mpr (.inl (blank a0))).symm
    rcases bx with ⟨b0,y0⟩|⟨A,B,p,pb,xy⟩
    · have ab' : am_mul Q e o a b c := .inr ⟨H,J,h,ha,bc⟩
      exact ((vanishes ec' ex cx).mpr (.inl ((vanishes ea eb ab').mpr (.inr (blank b0))))).trans
        ((vanishes ea ey' ay).mpr (.inr (blank y0))).symm
    obtain ⟨t,yt⟩ := h.1.1 y
    have ct : am_mul Q e o c x t := .inr ⟨_,_,pmv_join p h,⟨b,pb,bc⟩,⟨y,xy,yt⟩⟩
    exact (unique ec' ex cx ct).trans (unique ea ey' (.inr ⟨H,J,h,ha,yt⟩) ay)
  refine ⟨pin,unit,fun _ _ _ ea eb m => vanishes ea eb m,
    fun _ _ _ _ _ _ _ ea eb ex ab bx cx ay => assoc ea eb ex ab bx cx ay,?_⟩
  intro a ea na
  obtain ⟨H,J,h,ha⟩ := (access a ea).resolve_left (fun r => na (blank (am_rev r)))
  have ne : e ≠ o := fun eo => na ((pin a).mp fun k =>
    (h.1.2.2 ha k).mp (eo.symm ▸ axis_zero zero k))
  obtain ⟨b,be⟩ := h.1.2.1 e
  have eb := (h.1.2.2 be e).mpr am_unit
  have ab : am_mul Q e o a b e := .inr ⟨H,J,h,ha,be⟩
  have nb : b ≠ o := fun bo => ne ((vanishes ea eb ab).mpr (.inr bo))
  obtain ⟨_,_,l,r⟩ := product a b ea eb
  have ba := (r e).mpr ((l e).mp ab)
  have undo {s t x y : X} (es : Aligned Q e s) (et : Aligned Q e t)
      (ts : am_mul Q e o t s e) (ex : Aligned Q e x) (ey : Aligned Q e y)
      (xy : am_mul Q e o s x y) : am_mul Q e o t y x := by
    obtain ⟨v,_,m,_⟩ := product t y et ey
    exact (m x).mpr (assoc et es ex ts xy ((unit x ex x).1.mpr rfl) ((m v).mpr rfl))
  have left {t : X} (p : am_mul Q e o a t e) : t=b := by
    have et : Aligned Q e t := by
      rcases p with ⟨_,eo⟩|⟨_,_,m,_,te⟩
      · exact (ne (blank eo)).elim
      exact (m.1.2.2 te e).mpr am_unit
    exact (unit b eb t).2.mp (undo ea eb ba et am_unit p)
  refine ⟨b,eb,nb,?_,?_,fun x y ex ey => ⟨undo ea eb ba ex ey,undo eb ea ab ey ex⟩⟩
  · intro t
    exact ⟨left,fun tb => tb.symm ▸ ab⟩
  intro t
  refine ⟨fun p => ?_,fun tb => tb.symm ▸ ba⟩
  have et : Aligned Q e t := by
    rcases p with ⟨to',_⟩|⟨_,_,m,ht,_⟩
    · exact (blank to').symm ▸ axis_zero zero e
    exact (m.1.2.2 ht e).mp am_unit
  obtain ⟨_,_,s,t'⟩ := product t a et ea
  exact left ((t' e).mpr ((s e).mp p))

end Joint
end Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
end Profile.OrbitPlane
end Concise.NativeIncidenceDiagram.LocalBook

#print axioms Concise.NativeIncidencePlane.Origin
#print axioms Concise.NativeIncidencePlane.Radial
#print axioms Concise.NativeIncidenceDiagram.LocalBook.SameRow
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.LineMotion
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.total_aligned_flip
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Chain
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_pair
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_mul
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.pmv_join
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.hs_exact_id
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_refl
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_rev
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.rw_align
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.am_unit
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.hs_col_blank
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.axis_zero
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.axis_blank
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.axis_direction
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.axis_product_iff
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.axis_product_laws
