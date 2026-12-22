import ParticleOperatorReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}


/-- The four responses of either orientation of the quarter turn.
    The square is the additive inverse of the unit, and the cube
    agrees with the adjoint of the turn. -/
theorem particle_phase_values (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (hi : Turn Q e o i) :
    ∃ g p, IntrinsicSum Q e g o ∧ IntrinsicSum Q i p o ∧ am_star Q e o i p ∧
      rpow_at Q e o i o e ∧ rpow_at Q e o i e i ∧ rpow_at Q e o i r g ∧ rpow_at Q e o i t p ∧
      (¬ SameRow Q e i) ∧ (¬ SameRow Q e g) ∧ (¬ SameRow Q e p) ∧
      (¬ SameRow Q i g) ∧ (¬ SameRow Q i p) ∧ ¬ SameRow Q g p := by
  have ri := turn_axis w hi
  obtain ⟨p,_,star,_⟩ := am_star_total w ri
  have ip := (turn_star w hi star).1
  obtain ⟨g,eg,ii⟩ := hi
  obtain ⟨v,iv,_⟩ := am_total w ri g
  have vp := an_unique w (an_twice w eg ii ii iv) ip
  have one := rpow_one w ri
  have pair := rpow_succ one two ii
  have cube := rpow_succ pair three (am_move w iv am_refl am_refl vp)
  have no : ¬ am_star Q e o i i := an_no_real_root w eg ii
  have apart : ¬ SameRow Q i p := fun eq => no (am_star_move w star am_refl (am_rev eq))
  have real : ∀ {x}, am_star Q e o x x → (¬ SameRow Q x i) ∧ ¬ SameRow Q x p := by
    intro x self
    exact ⟨fun xi => no (am_star_move w self xi xi),
      fun xp => apart (am_trans (am_rev (am_star_congr w self (am_star_rev w star) xp)) xp)⟩
  have a := real am_star_one
  have b := real (an_self w eg)
  exact ⟨g,p,eg,ip,star,rpow_zero ri,one,pair,cube,a.1,an_distinct w eg,a.2,
    fun ig => b.1 (am_rev ig),apart,b.2⟩

/-- A single turn separates all attained orders. Its fourth power
    cannot be confused with order zero because the compact span
    does not admit order four. -/
theorem particle_phase_distinct (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (hi : Turn Q e o i)
    (left : SectionOrder Q e o K j) (right : SectionOrder Q e o K n)
    (first : rpow_at Q e o i j u) (second : rpow_at Q e o i n v) :
    SameRow Q u v ↔ SameRow Q j n := by
  refine ⟨?_,rpow_congr w first second am_refl⟩
  intro uv
  obtain ⟨g,p,_,_,_,zero,one,pair,cube,ei,eg,ep,ig,ip,gp⟩ := particle_phase_values w two three hi
  have same : ∀ {a b x y}, rpow_at Q e o i a x → rpow_at Q e o i b y →
      SameRow Q j a → SameRow Q n b → SameRow Q x y :=
    fun {_ _ _ _} ax by' ja nb =>
      am_trans (am_rev (rpow_congr w first ax am_refl ja)) (am_trans uv (rpow_congr w second by' am_refl nb))
  rcases (particle_spectrum w kc two three).mp left with jo|je|jr|jt
  · rcases (particle_spectrum w kc two three).mp right with no|ne|nr|nt
    · exact am_trans jo (am_rev no)
    · exact False.elim (ei (same zero one jo ne))
    · exact False.elim (eg (same zero pair jo nr))
    · exact False.elim (ep (same zero cube jo nt))
  · rcases (particle_spectrum w kc two three).mp right with no|ne|nr|nt
    · exact False.elim (ei (am_rev (same one zero je no)))
    · exact am_trans je (am_rev ne)
    · exact False.elim (ig (same one pair je nr))
    · exact False.elim (ip (same one cube je nt))
  · rcases (particle_spectrum w kc two three).mp right with no|ne|nr|nt
    · exact False.elim (eg (am_rev (same pair zero jr no)))
    · exact False.elim (ig (am_rev (same pair one jr ne)))
    · exact am_trans jr (am_rev nr)
    · exact False.elim (gp (same pair cube jr nt))
  · rcases (particle_spectrum w kc two three).mp right with no|ne|nr|nt
    · exact False.elim (ep (am_rev (same cube zero jt no)))
    · exact False.elim (ip (am_rev (same cube one jt ne)))
    · exact False.elim (gp (am_rev (same cube pair jt nr)))
    · exact am_trans jt (am_rev nt)

/-- The response equation for a single scalar defines a shared
    space. This step uses no grading and no special scalar. -/
theorem particle_gain_space (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (i u : X) :
    SharedSpace Q e o K L (fun F' =>
      SectionSpan Q e o (fun _ => True) K F' ∧ SectionGain Q e o F' i u) := by
  refine ⟨fun _ h => h.1,⟨?_,?_⟩,?_,?_⟩
  · rintro a F' ra ⟨sec,gain⟩
    refine ⟨fun _ col mul add eq => mul a _ ra (sec _ col mul add eq),?_⟩
    rintro x y z ix ⟨m,fm,am⟩
    obtain ⟨v,um,fy⟩ := gain _ _ _ ix fm
    obtain ⟨_,uz,_⟩ := am_total w (ad_axis w um) z
    exact ⟨_,uz,v,fy,raq_cross w um am uz⟩
  · rintro F' G' ⟨sec,gain⟩ ⟨sec',gain'⟩
    refine ⟨fun _ col mul add eq => add _ _ (sec _ col mul add eq) (sec' _ col mul add eq),?_⟩
    rintro x y z ix ⟨m,p,fm,gp,mp⟩
    obtain ⟨_,um,fy⟩ := gain _ _ _ ix fm
    obtain ⟨_,up,gy⟩ := gain' _ _ _ ix gp
    obtain ⟨_,uz,_⟩ := am_total w (ad_axis w um) z
    exact ⟨_,uz,_,_,fy,gy,ag_distrib w mp um up uz⟩
  · rintro F' G' ⟨sec,gain⟩ same
    refine ⟨fun _ col mul add eq => eq _ _ (sec _ col mul add eq) same,?_⟩
    intro x y z ix hit
    obtain ⟨v,uz,fy⟩ := gain _ _ _ ix ((same x z).mpr hit)
    exact ⟨v,uz,(same y v).mp fy⟩
  rintro R' F' G' kr _ ⟨sec,gain⟩ mv
  have pull := section_pull (B:=fun _ => True) kr (fun _ => Iff.rfl) sec
  refine ⟨fun _ col mul add eq => eq _ _ (pull.1 _ col mul add eq)
    (fun x z => (section_graph kr mv x z).symm),?_⟩
  intro x y z ix hit
  obtain ⟨a,ax⟩ := kr.onto x
  obtain ⟨b,by'⟩ := kr.onto y
  have ia := (hs_action_linear w kc lp (hs_action_reverse kr)).2.2.2 ax by' ix
  obtain ⟨v,uz,fb⟩ := gain _ _ _ ia ((mv ax z).mpr hit)
  exact ⟨v,uz,(mv by' v).mp fb⟩

/-- On the entire span, measuring a single quarter turn at every
    input detects a full scaling law. Test each minimal family in
    the response space using one live member. The inclusion theorem
    then reassembles all components, including blank ones. -/
theorem particle_phase_grade (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (hi : Turn Q e o i) (order : SectionOrder Q e o K j)
    (sec : SectionSpan Q e o (fun _ => True) K F') :
    SectionPower Q e o F' j ↔ ∃ u, rpow_at Q e o i j u ∧ SectionGain Q e o F' i u := by
  constructor
  · intro power
    have cj := ((particle_order_range w kc two three four).mp order).1
    obtain ⟨u,_,pow,_⟩ := rpow_total w (turn_axis w hi) cj
    exact ⟨u,pow,particle_power_gain w power pow⟩
  rintro ⟨u,pow,gain⟩
  have witness : ∃ G', PowerSpace Q e o K j G' := by
    obtain ⟨G',gg,_,pg⟩ := order
    exact ⟨G',gg,pg⟩
  have includeAll := particle_sector_inclusion w kc lp two three four
    (particle_gain_space w kc lp i u) (particle_power_space w kc lp j) witness
  suffices sub : ∀ G', (SectionSpan Q e o (fun _ => True) K G' ∧ SectionGain Q e o G' i u) →
      PowerSpace Q e o K j G' from (sub F' ⟨sec,gain⟩).2
  apply includeAll.mpr
  intro 𝒜 atom inside G' member
  obtain ⟨n,ord,same⟩ := (particle_atoms w kc lp two three four).mp atom
  obtain ⟨H',x,z,mem,hit,nz⟩ := atom.2.1
  obtain ⟨hh,ph⟩ := (same H').mp mem
  obtain ⟨y,ix,_⟩ := am_total w (turn_axis w hi) x
  obtain ⟨_,_,other,vz,hy⟩ := ph _ _ _ _ ix hit
  obtain ⟨_,uz,hy'⟩ := (inside H' mem).2 _ _ _ ix hit
  have eq := particle_section_single w kc two three hh hy hy'
  have vu := particle_action_cancel w nz (am_move w vz am_refl am_refl eq) uz
  have nj := (particle_phase_distinct w kc two three hi ord order other pow).mp vu
  exact ((particle_sector_equal w kc two three ord).mpr nj G').mp ((same G').mp member)

#print axioms particle_phase_values
#print axioms particle_phase_distinct
#print axioms particle_gain_space
#print axioms particle_phase_grade
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
