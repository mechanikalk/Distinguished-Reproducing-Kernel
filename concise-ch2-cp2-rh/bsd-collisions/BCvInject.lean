import BCvLabel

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

/-- A name for a hit works if every equivalent name is also a hit. -/
theorem bcv_live (w : rw_marked Q e o f M D P) (read : CountRead Q e o C m a s)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xm : Within Q e o x m)
    (all : ∀ y, SameRow Q x y → C y) : ¬ SameRow Q a o := by
  refine (read (fun u c _ => rc_count Q e o c ∧ (Within Q e o x u → ¬ SameRow Q c o)) ?_ ?_).2 xm
  · intro u c _ uo co _
    refine ⟨rc_null co,?_⟩
    rintro ⟨d,hd,xd⟩ _
    exact nx (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl uo).mp xd)).1
  rintro u v j l k r _ ⟨hj,ih⟩ uv (⟨_,jk,_⟩|⟨miss,jk,_⟩)
  · exact ⟨rc_succ hj jk,fun _ => roc_live w hj jk⟩
  exact ⟨count_move w hj jk,fun xv ko =>
    ih (bqh_back w uv xv (fun eq => miss (all v eq))) (am_trans jk ko)⟩

/-- Compare two scans by sending every source hit to a target hit.
    The images of different source hits must be disjoint. -/
theorem bcv_inject (w : rw_marked Q e o f M D P)
    (left : CountRead Q e o C m a s) (right : CountRead Q e o H' n b t)
    (hit : ∀ i, BQSeen Q e o C m i →
      ∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ Within Q e o j n ∧
        (∀ v, SameRow Q j v → H' v) ∧ R i j)
    (sep : ∀ i j x y, BQSeen Q e o C m i → BQSeen Q e o C m j →
      R i x → R j y → SameRow Q x y → SameRow Q i j) :
    Within Q e o a b := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine left (fun u c _ => Within Q e o u m → ∀ (J : X → Prop) k r,
    CountRead Q e o J n k r →
    (∀ i, BQSeen Q e o C u i →
      ∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ Within Q e o j n ∧
        (∀ v, SameRow Q j v → J v) ∧ R i j) →
    Within Q e o c k) ?_ ?_ (bo_inside w) H' b t right hit
  · intro _ c _ _ co _ _ _ k r scan _
    exact ⟨k,(count_read_counts w scan).2.1,(ag_rows w (am_rev co) am_refl am_refl).mp (zero k).1⟩
  intro u v c _ d _ hu ih uv step vm J k r scan images
  have um := within_trans w (show Within Q e o u v from ⟨e,count_one w,uv⟩) vm
  have old : ∀ i, BQSeen Q e o C u i → BQSeen Q e o C v i :=
    fun i h => ⟨h.1,h.2.1,within_trans w h.2.2.1 ⟨e,count_one w,uv⟩,h.2.2.2⟩
  rcases step with ⟨cv,cd,_⟩|⟨_,cd,_⟩
  · have hv := rc_succ hu uv
    have nv := roc_live w hu uv
    obtain ⟨y,hy,ny,yn,all,vy⟩ := images v ⟨hv,nv,bo_inside w,cv⟩
    obtain ⟨f₁,s₁,g₁,r₁,yes,no,fg⟩ := bqp_partition (U:=fun t => SameRow Q y t)
      w (fun t _ => hs_row_cases w y t) scan
    have hold := be_pos w (count_read_counts w yes).2.1
      (bcv_live w yes hy ny yn (fun t yt => ⟨all t yt,yt⟩))
    refine bds_harmonic_add w (ih um _ g₁ r₁ no ?_) hold cd (an_swap w fg)
    intro i seen
    obtain ⟨x,hx,nx,xn,all',ix⟩ := images i (old i seen)
    refine ⟨x,hx,nx,xn,?_,ix⟩
    intro t xt
    refine ⟨all' t xt,?_⟩
    intro yt
    have iv := sep i v x y
      ⟨seen.1,seen.2.1,within_trans w seen.2.2.1 um,seen.2.2.2⟩
      ⟨hv,nv,vm,cv⟩ ix vy (am_trans xt (am_rev yt))
    obtain ⟨z,hz,iz⟩ := seen.2.2.1
    exact read_no_back w ⟨e,count_one w,am_one_live w,uv⟩
      ⟨z,hz,(ag_rows w iv am_refl am_refl).mp iz⟩
  obtain ⟨z,hz,cz⟩ := ih um J k r scan (fun i h => images i (old i h))
  exact ⟨z,hz,(ag_rows w cd am_refl am_refl).mp cz⟩

theorem bcv_full (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p) :
    ∃ s, CountRead Q e o (fun _ => SameRow Q e e) p p s := by
  refine rc_induct hp (fun u => ∃ s, CountRead Q e o (fun _ => SameRow Q e e) u u s)
    (fun _ uo => ⟨o,count_read_start uo uo am_refl⟩) ?_
  rintro u v hu ⟨s,scan⟩ uv
  obtain ⟨t,sv⟩ := (an_group w).reversible.toProbeSum.total s v
  exact ⟨t,count_read_next hu scan uv (.inl ⟨am_refl,uv,sv⟩)⟩

/-- Add the unit to index a zero-based label in the scan of all hits. -/
theorem bcv_conic_pack (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (read : CountRead Q e o C m a s) (label : BCvLabel Q e o p m C R)
    (injective : ∀ i j u, BQSeen Q e o C m i → BQSeen Q e o C m j →
      R i u → R j u → SameRow Q i j) : Within Q e o a p := by
  obtain ⟨l,scan⟩ := bcv_full w hp
  refine bcv_inject (R:=fun i j => ∃ t, R i t ∧ IntrinsicSum Q t e j) w read scan ?_ ?_
  · intro i seen
    obtain ⟨t,ht,⟨d,hd,nd,td⟩,it⟩ := (label i seen).1
    obtain ⟨j,tj⟩ := (an_group w).reversible.toProbeSum.total t e
    obtain ⟨z,hz,zd⟩ := (rc_cases hd).resolve_left nd
    exact ⟨j,rc_succ ht tj,roc_live w ht tj,⟨z,hz,defect_assoc w tj (an_swap w zd) td⟩,
      fun _ _ => am_refl,t,it,tj⟩
  rintro i j x y hi hj ⟨t,it,tx⟩ ⟨u,ju,uy⟩ xy
  exact injective i j u hi hj ((label i hi).2.2 t u it (rc_injective w tx uy xy)) ju

#print axioms bcv_live
#print axioms bcv_inject
#print axioms bcv_full
#print axioms bcv_conic_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
