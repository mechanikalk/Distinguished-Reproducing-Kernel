import RHShellScale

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

/-- Removing a nonnegative summand preserves a strict upper bound. -/
theorem shell_below (w : rw_marked Q e o f M D P)
    (dl : IntrinsicSum Q d l m) (nl : ro_real_square Q e o l) (ma : ro_less Q e o m a) :
    ro_less Q e o d a := by
  obtain ⟨v,pv,mv⟩ := ma
  obtain ⟨t,lt⟩ := (an_group w).reversible.toProbeSum.total l v
  exact ⟨t,ro_rise w nl pv lt,az_rotate w dl lt mv⟩

/-- One positive half-tolerance works uniformly on the whole ball,
    for every representative of the radius and of the two gaps. -/
theorem shell_tolerance (w : rw_marked Q e o f M D P) (pa : ro_positive Q e o a) :
    ∃ b, ro_positive Q e o b ∧ IntrinsicSum Q b b a ∧
      ∀ x r m u d, rball Q e o x → ap_value Q e o x x r →
        hs_pair Q e o false e x e x m → ro_real_square Q e o u →
        am_mul Q e o u u r → IntrinsicSum Q u d e →
        (ro_less Q e o m a → ro_less Q e o d a) ∧
        (ro_less Q e o d b → ro_less Q e o m a) := by
  have g := an_group w
  obtain ⟨t,two⟩ := g.reversible.toProbeSum.total e e
  have rt := an_sum_axis w am_unit am_unit two
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨b,bt⟩ := ap_divide w rt (am_star_axis w (ro_self w pa.1)) pt.2
  have tb := aq_comm w bt rt
  have pb : ro_positive Q e o b :=
    ⟨ro_quot w pt.1 pa.1 pt.2 bt,fun z => pa.2 ((am_zero w bt).mpr (.inl z))⟩
  refine ⟨b,pb,ad_right w g two am_one_left am_one_left tb,?_⟩
  intro x r m u d bx xx minus nu uu ud
  obtain ⟨v,l,j,s,uv,_,_,nl,vl,_,nj,vv,mj⟩ := shell_squeeze w xx minus bx nu uu
  have vd := g.cancel uv ud am_refl
  obtain ⟨z,tv,_⟩ := am_total w rt v
  have ts := am_move w tv am_refl am_refl (g.single (ad_right w g two am_one_left am_one_left tv) vv)
  exact ⟨fun lt => ro_lt_rows w (shell_below w vl nl lt) vd am_refl,
    fun lt => shell_below w mj nj ((ro_dilate w pt ts tb).mp (ro_lt_rows w lt (am_rev vd) am_refl))⟩

/-- For each tolerance there is an index after which every reading is
    below that tolerance. The relation S specifies which indices follow.
    No global choice of a radius or a denominator function is required. -/
def ShellLimit (Q : X → X → Prop) (e o : X) :=
  ∀ (ι : Type) (S : ι → ι → Prop) (x : ι → X), (∀ i, rball Q e o (x i)) →
    ((∀ a, ro_positive Q e o a → ∃ j, ∀ i, S j i →
      ∀ m, hs_pair Q e o false e (x i) e (x i) m → ro_less Q e o m a) ↔
    (∀ a, ro_positive Q e o a → ∃ j, ∀ i, S j i →
      ∀ r u d, ap_value Q e o (x i) (x i) r → ro_real_square Q e o u →
        am_mul Q e o u u r → IntrinsicSum Q u d e → ro_less Q e o d a))

theorem shell_limit (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    ShellLimit Q e o := by
  intro ι S x ball
  constructor
  · intro near a pa
    obtain ⟨_,_,_,bound⟩ := shell_tolerance w pa
    obtain ⟨j,tail⟩ := near a pa
    refine ⟨j,?_⟩
    intro i ji r u d xx nu uu ud
    obtain ⟨m,minus⟩ := hs_total w false am_unit am_unit (x i) (x i)
    exact (bound _ _ _ _ _ (ball i) xx minus nu uu ud).1 (tail i ji m minus)
  intro near a pa
  obtain ⟨b,pb,_,bound⟩ := shell_tolerance w pa
  obtain ⟨j,tail⟩ := near b pb
  refine ⟨j,?_⟩
  intro i ji m minus
  obtain ⟨r,xx,_⟩ := ap_total w (x i) (x i)
  obtain ⟨u,nu,uu,_⟩ := shell_radius w pin xx
  obtain ⟨d,ud⟩ := (an_group w).reversible.onto u e
  exact (bound _ _ _ _ _ (ball i) xx minus nu uu ud).2 (tail i ji r u d xx nu uu ud)

#print axioms shell_below
#print axioms shell_tolerance
#print axioms ShellLimit
#print axioms shell_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
