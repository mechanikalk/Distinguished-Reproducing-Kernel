import BSqReturn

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

/-- Equal cross products determine the depth whenever the surviving
    count is positive and strictly smaller than the full count. -/
theorem bsr_ratio (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (lt : Smaller Q e o m t)
    (ti : rpow_at Q e o t i x) (mi : rpow_at Q e o m i y)
    (tj : rpow_at Q e o t j z) (mj : rpow_at Q e o m j a)
    (eq : ∀ u v, am_mul Q e o x a u → am_mul Q e o y z v → SameRow Q u v) :
    SameRow Q i j := by
  have nt : ¬ SameRow Q t o := by
    intro zero
    obtain ⟨g,hg,_,mg⟩ := lt
    exact nm (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl zero).mp mg)).1
  have forward : ∀ i j x y z a k, rc_count Q e o k → IntrinsicSum Q i k j →
      rpow_at Q e o t i x → rpow_at Q e o m i y →
      rpow_at Q e o t j z → rpow_at Q e o m j a →
      (∀ u v, am_mul Q e o x a u → am_mul Q e o y z v → SameRow Q u v) →
      SameRow Q i j := by
    intro i j x y z a k hk ik tx my tz ma cross
    rcases rc_cases hk with ko|⟨l,hl,lk⟩
    · exact (rc_add_zero w ko).mp ik
    obtain ⟨p,tp,hp⟩ := bmo_pow w ht hk
    obtain ⟨q,mq,hq⟩ := bmo_pow w hm hk
    have xp := (rpow_add_iff w tx tp ik).mp tz
    have yq := (rpow_add_iff w my mq ik).mp ma
    obtain ⟨b,hb,xy⟩ := cd_mul w (bmo_count w ht tx) (bmo_count w hm my)
    obtain ⟨u,_,bq⟩ := cd_mul w hb hq
    obtain ⟨v,_,bp⟩ := cd_mul w hb hp
    have uv := cross u v (bhc_assoc w xy yq bq)
      (bhc_assoc w (aq_comm w xy (rpow_axis w my)) xp bp)
    have nb := aq_live w xy (bmo_live w nt tx) (bmo_live w nm my)
    have pq := (am_cancel w nb bp bq).mpr (am_rev uv)
    exact (read_no_back w lt (bmo_order w ht hm hl lk tp mq
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr pq⟩)).elim
  obtain ⟨k,hk,ik|jk⟩ := rc_distance w (rpow_count ti) (rpow_count tj)
  · exact forward i j x y z a k hk ik ti mi tj mj eq
  exact am_rev (forward j i z a x y k hk jk tj mj ti mi
    (fun u v zy ax => am_rev (eq v u (aq_comm w ax (rpow_axis w ti))
      (aq_comm w zy (rpow_axis w mi)))))

#print axioms bsr_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
