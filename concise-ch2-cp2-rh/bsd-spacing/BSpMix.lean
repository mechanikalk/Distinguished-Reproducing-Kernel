import BBReturn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Multiply by the common multiple l before summing. The divisor d
    fixes its own multiplier, so both signs of the entry survive. -/
def BSpSlice (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (l d z : X) : Prop :=
  ∃ q x, rc_count Q e o q ∧ am_mul Q e o d q l ∧ F d x ∧ am_mul Q e o q x z

/-- Drop between successive scaled spacings of the actual unit row. -/
def BSpGap (Q : X → X → Prop) (e o n d r : X) : Prop :=
  ∃ b x y u v, IntrinsicSum Q d e b ∧ BKAt Q e o (BAOnes Q e) n d x ∧
    BKAt Q e o (BAOnes Q e) n b y ∧ am_mul Q e o d x u ∧
    am_mul Q e o b y v ∧ IntrinsicSum Q v r u

/-- Two simultaneous sums. The same gap is added to the first and
    multiplies the signed prefix in the second. -/
def BSpMix (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (n l i a b : X) : Prop :=
  ∀ C : X → X → X → Prop,
    (∀ j x y, SameRow Q j o → SameRow Q x o → SameRow Q y o → C j x y) →
    (∀ j d x y s r z u v, rc_count Q e o j → C j x y → IntrinsicSum Q j e d →
      Within Q e o d n → BOScan Q e o (BSpSlice Q e o F l) o d s → Whole Q e o s →
      BSpGap Q e o n d r → rc_count Q e o r → Within Q e o r n →
      am_mul Q e o r s z → IntrinsicSum Q x r u → IntrinsicSum Q y z v → C d u v) →
    C i a b

theorem bsp_mix_move (w : rw_marked Q e o f M D P)
    (mix : BSpMix Q e o F n l i a b) (ax : SameRow Q a x) (by' : SameRow Q b y) :
    BSpMix Q e o F n l i x y := by
  intro C start step
  refine mix (fun j u v => ∀ x y, SameRow Q u x → SameRow Q v y → C j x y) ?_ ?_ x y ax by'
  · exact fun j _ _ jo uo vo x y ux vy =>
      start j x y jo (am_trans (am_rev ux) uo) (am_trans (am_rev vy) vo)
  intro j d a b s r z u v hj ih jd dn scan hs gap hr rn rz ar bz x y ux vy
  exact step j d a b s r z x y hj (ih a b am_refl am_refl) jd dn scan hs gap hr rn rz
    ((ag_rows w am_refl am_refl ux).mp ar) ((ag_rows w am_refl am_refl vy).mp bz)

/-- Moving the clearing factor from the coefficient to the prefix
    inserts exactly the factor d on the unit spacing. -/
theorem bsp_scale (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hq : rc_count Q e o q) (hx : Whole Q e o x)
    (ht : rc_count Q e o t) (dq : am_mul Q e o d q l) (qx : am_mul Q e o q x y)
    (dt : am_mul Q e o d t u) (xt : am_mul Q e o x t a) (la : am_mul Q e o l a b) :
    am_mul Q e o u y b := by
  have hL := count_mul w hd hq dq
  obtain ⟨z,lx,_⟩ := am_total w (cd_axis w hL) x
  have dy := bhc_assoc w dq qx lx
  have zt := am_compose w lx xt la
  have hy := am_star_axis w (whole_real w (whole_mul w (.inl hq) hx qx))
  obtain ⟨v,ty,_⟩ := am_total w (cd_axis w ht) y
  have dv := bhc_assoc w dy (aq_comm w ty hy) zt
  exact am_compose w dt ty dv

#print axioms BSpSlice
#print axioms BSpGap
#print axioms BSpMix
#print axioms bsp_mix_move
#print axioms bsp_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
