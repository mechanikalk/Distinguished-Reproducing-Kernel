import ParticleTogetherCycle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Three consecutive translations by the same amount return to
    the starting row. That amount vanishes, since three is live. -/
theorem particle_together_close (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∃ h, am_mul Q e o l x h ∧ IntrinsicSum Q z h b)
    (second : ∃ h, am_mul Q e o l x h ∧ IntrinsicSum Q a h z)
    (third : ∃ h, am_mul Q e o l x h ∧ IntrinsicSum Q b h a) :
    SameRow Q a b := by
  obtain ⟨h,lh,zh⟩ := first
  obtain ⟨i,li,ai⟩ := second
  obtain ⟨j,lj,bj⟩ := third
  have ah := (ag_rows w am_refl (am_congr w li lh am_refl am_refl) am_refl).mp ai
  have bh := (ag_rows w am_refl (am_congr w lj lh am_refl am_refl) am_refl).mp bj
  have law := an_group w
  have add := law.reversible.toProbeSum
  obtain ⟨n,hh⟩ := add.total h h
  obtain ⟨m,nh⟩ := add.total n h
  have am := az_rotate w (az_rotate w ah hh zh) nh bh
  have mo := law.cancel am (add.zero (ra_origin w) a).2 am_refl
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨u,th,_⟩ := am_total w rt h
  have nu := ad_right w law three ((ri_double w two).mpr hh) am_one_left th
  rcases (am_zero w th).mp (am_trans (law.single nu nh) mo) with to'|ho
  · exact False.elim (roc_live w (rc_succ (count_one w) two) three to')
  exact am_rev ((rc_add_zero w ho).mp bh)

/-- The first gain must be the unit even if the test after the
    change of frame allows a completely independent second gain.
    Three cyclic differences force the same two readings to agree,
    and squaring the third area action rules this out on a live table. -/
theorem particle_together_free (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (neg : IntrinsicSum Q e g o)
    (split : SplitMotion Q K B' R') (ks : TableAction K S')
    (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v a, R' x u → R' y v → wa Q e f o x y a → wa Q e f o u v a)
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (kh : TableAction K (AreaOutput Q e o f H'))
    (ki : TableAction K (AreaOutput Q e o f I'))
    (kj : TableAction K (AreaOutput Q e o f J'))
    (vw : ∀ x u p, AreaOutput Q e o f J' x u → AreaOutput Q e o f I' u p →
      AreaOutput Q e o f H' x p)
    (wu : ∀ x u p, AreaOutput Q e o f H' x u → AreaOutput Q e o f J' u p →
      AreaOutput Q e o f I' x p)
    (sv : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f I' u p →
      IntrinsicSum Q x p o)
    (sw : ∀ x u p, AreaOutput Q e o f J' x u → AreaOutput Q e o f J' u p →
      IntrinsicSum Q x p o)
    (c : Coupling Q e o t K Φ) (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (move : CouplingMove (AreaOutput Q e o f H') Ψ Φ)
    (left : CoupledTrace Q e o R' S' Φ q)
    (right : CoupledTrace Q e o R' S' Ψ l) : SameRow Q q e := by
  have law := an_group w
  obtain ⟨h,qh⟩ := law.reversible.onto q e
  rcases ro_cases w h with ho|nh
  · exact (rc_add_zero w ho).mp qh
  have ne : ¬ SameRow Q q e := fun eq =>
    nh (law.cancel qh (law.reversible.toProbeSum.zero (ra_origin w) q).2 (am_rev eq))
  have anti := particle_together_minus w kc lp two three select neg split ks inv c left ne
  have odd : ∀ x y u v a b, IntrinsicSum Q x u o → IntrinsicSum Q y v o →
      Φ x y a → Φ u v b → IntrinsicSum Q a b o :=
    fun _ _ _ _ _ _ xu yv xa ub => particle_together_odd w kc lp two three select neg c xu yv xa ub
  have one := particle_together_cycle (I':=I') (J':=J') (H':=H') w kc lp two three
    split.1 ks inv area ih hj kh ki vw wu sv c move anti odd right
  have next := particle_together_next (I':=I') (J':=J') (H':=H') w kc lp two three
    split.1 ks inv area ji hj c anti one
  have last := particle_together_next (I':=J') (J':=H') (H':=I') w kc lp two three
    split.1 ks inv area hj ih c anti next
  have fixed : ∀ x y u v a b, AreaOutput Q e o f J' x u → AreaOutput Q e o f J' y v →
      Φ x y a → Φ u v b → SameRow Q a b := by
    intro x y u v a b xu yv xa ub
    obtain ⟨s,sx⟩ := kh.onto x
    obtain ⟨t',ty⟩ := kh.onto y
    obtain ⟨p,sp⟩ := kj.total s
    obtain ⟨k,tk⟩ := kj.total t'
    have su := wu s x u sx xu
    have tv := wu t' y v ty yv
    obtain ⟨i,si⟩ := (particle_span w kc two three (c.2.1 s) t').1
    obtain ⟨z,pz⟩ := (particle_span w kc two three (c.2.1 p) k).1
    exact particle_together_close w two three
      (one s t' u v p k i b z su tv sp tk si ub pz)
      (next s t' p k x y i z a sp tk sx ty si pz xa)
      (last s t' x y u v i a b sx ty su tv si xa ub)
  obtain ⟨x,y,a,xa,na⟩ := live
  obtain ⟨u,xu⟩ := kj.total x
  obtain ⟨v,yv⟩ := kj.total y
  obtain ⟨p,up⟩ := kj.total u
  obtain ⟨k,vk⟩ := kj.total v
  obtain ⟨b,ub⟩ := (particle_span w kc two three (c.2.1 u) v).1
  obtain ⟨z,pz⟩ := (particle_span w kc two three (c.2.1 p) k).1
  have az := am_trans (fixed x y u v a b xu yv xa ub) (fixed u v p k b z up vk ub pz)
  have opp := odd x y p k a z (sw x u p xu up) (sw y v k yv vk) xa pz
  exact False.elim (na ((an_fixed w opp).mp az))

#print axioms particle_together_close
#print axioms particle_together_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
