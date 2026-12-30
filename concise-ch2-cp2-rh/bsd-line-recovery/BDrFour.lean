import BDrPair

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The same two intercepts are used at both sums of abscissas. -/
theorem bdr_linear (w : rw_marked Q e o f M D P)
    (ne : ¬ SameRow Q s t)
    (As : am_mul Q e o A s a) (Es : am_mul Q e o E s b)
    (At : am_mul Q e o A t c) (Et : am_mul Q e o E t d)
    (BB : IntrinsicSum Q B B i) (JJ : IntrinsicSum Q J J j)
    (ai : IntrinsicSum Q a i k) (bj : IntrinsicSum Q b j k)
    (ci : IntrinsicSum Q c i l) (dj : IntrinsicSum Q d j l) :
    SameRow Q A E ∧ SameRow Q B J := by
  have grp := an_group w
  obtain ⟨g,sg⟩ := grp.reversible.onto s t
  have ng : ¬ SameRow Q g o := fun go => ne ((rc_add_zero w go).mp sg)
  obtain ⟨m,Ag,_⟩ := am_total w (ad_axis w As) g
  obtain ⟨n,Eg,_⟩ := am_total w (ad_axis w Es) g
  have km := bp_sum w (an_swap w ai) (an_swap w ci) (ag_distrib w sg As Ag At)
  have kn := bp_sum w (an_swap w bj) (an_swap w dj) (ag_distrib w sg Es Eg Et)
  have ae := ho_cancel w ng (am_move w Ag am_refl am_refl (grp.cancel km kn am_refl)) Eg
  have ab := am_congr w As Es ae am_refl
  have ij := grp.cancel ((ag_rows w ab am_refl am_refl).mp ai) bj am_refl
  exact ⟨ae,ri_half_unique w BB JJ ij⟩

/-- Four triples share their abscissas. No choice of slopes, ordinates,
    representative range, prime, or signed totals enters the comparison. -/
theorem bdr_four (w : rw_marked Q e o f M D P)
    (xu : ¬ SameRow Q x u) (xv : ¬ SameRow Q x v) (uv : ¬ SameRow Q u v)
    (ab : ¬ SameRow Q a b) (cd : ¬ SameRow Q c d)
    (la : BULine Q e o A B x u a) (lb : BULine Q e o A B x u b)
    (lc : BULine Q e o A B x v c) (ld : BULine Q e o A B x v d)
    (ra : BULine Q e o E J x u a) (rb : BULine Q e o E J x u b)
    (rc : BULine Q e o E J x v c) (rd : BULine Q e o E J x v d) :
    SameRow Q A E ∧ SameRow Q B J := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨_,_,_,_,_,_,⟨_,_,⟨_,_,_,_,_,_,_,_,Ax,_⟩,_⟩,_⟩ := id la
  obtain ⟨_,_,_,_,_,_,⟨_,_,⟨_,_,_,_,_,_,_,_,Ex,_⟩,_⟩,_⟩ := id ra
  obtain ⟨s,xs⟩ := plus x u
  obtain ⟨t,xt⟩ := plus x v
  have st : ¬ SameRow Q s t := fun eq => uv (grp.cancel xs xt eq)
  obtain ⟨i,BB⟩ := plus B B
  obtain ⟨j,JJ⟩ := plus J J
  obtain ⟨p,As,_⟩ := am_total w (ad_axis w Ax) s
  obtain ⟨q,Es,_⟩ := am_total w (ad_axis w Ex) s
  obtain ⟨r,At,_⟩ := am_total w (ad_axis w Ax) t
  obtain ⟨m,Et,_⟩ := am_total w (ad_axis w Ex) t
  obtain ⟨_,pi⟩ := plus p i
  obtain ⟨_,qj⟩ := plus q j
  obtain ⟨_,ri⟩ := plus r i
  obtain ⟨_,mj⟩ := plus m j
  have first := bdr_pair w xu ab la lb ra rb xs As Es BB JJ pi qj
  have second := bdr_pair w xv cd lc ld rc rd xt At Et BB JJ ri mj
  exact bdr_linear w st As Es At Et BB JJ ((ag_rows w am_refl am_refl first).mp pi) qj
    ((ag_rows w am_refl am_refl second).mp ri) mj

#print axioms bdr_linear
#print axioms bdr_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
