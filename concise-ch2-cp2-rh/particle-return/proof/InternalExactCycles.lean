import InternalArea

set_option autoImplicit false
set_option genInjectivity false

-- ParticleMeanScale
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

/-- Two successive multipliers act by their product, on every
    section graph, including the zero graph. -/
theorem particle_mean_scale (w : rw_marked Q e o f M D₀ P)
    (rb : Aligned Q e b) (ab : am_mul Q e o a b c) (H' : X → X → Prop) :
    Equivalent (SectionScale Q e o a (SectionScale Q e o b H')) (SectionScale Q e o c H') := by
  intro x y
  constructor
  · rintro ⟨v,⟨i,xi,bi⟩,av⟩
    exact ⟨i,xi,am_compose w ab bi av⟩
  rintro ⟨i,xi,ci⟩
  obtain ⟨v,bi,_⟩ := am_total w rb i
  exact ⟨v,⟨i,xi,bi⟩,particle_reassociate w ab bi ci⟩


theorem particle_mean_identity (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H') :
    Equivalent (SectionScale Q e o e H') H' := by
  intro x y
  constructor
  · rintro ⟨a,xa,ea⟩
    exact particle_section_rows w kc ph.1 xa (am_congr w am_one_left ea am_refl am_refl)
  exact fun xy => ⟨_,xy,am_one_left⟩


/-- Equivalent input sections define the same graph of outputs. -/
theorem particle_mean_area {e o f : X} {Q : X → X → Prop} (eq : Equivalent H' I') :
    Equivalent (AreaOutput Q e o f H') (AreaOutput Q e o f I') := by
  intro x u
  constructor
  · intro hit y
    obtain ⟨z,a,b,c,d,p,xy,xa,yb,zc,rest⟩ := hit y
    exact ⟨z,a,b,c,d,p,xy,(eq x a).mp xa,(eq y b).mp yb,(eq z c).mp zc,rest⟩
  intro hit y
  obtain ⟨z,a,b,c,d,p,xy,xa,yb,zc,rest⟩ := hit y
  exact ⟨z,a,b,c,d,p,xy,(eq x a).mpr xa,(eq y b).mpr yb,(eq z c).mpr zc,rest⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanAction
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

/-- A multiplier realizing an action must be live. -/
theorem particle_mean_nonzero (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H')
    (rs : Aligned Q e s)
    (act : TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))) :
    ¬ SameRow Q s o := by
  intro so
  obtain ⟨u,eu,_⟩ := particle_area_total w kc two three ph e
  obtain ⟨v,su,_⟩ := am_total w rs u
  have vo := (am_zero w su).mpr (.inl so)
  have ev := particle_closure_scale w eu su
  have vv := (hs_action_linear w kc lp act).1 ev ev (particle_primitive_basis w).2.1
  exact am_one_live w (ap_unique w (ap_compat w vv vo am_refl am_refl) (ap_zero w v))


/-- Transfer a compact action and recover both kernel faces. -/
theorem particle_mean_action (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (eq : Equivalent H' I')
    (act : TableAction K (AreaOutput Q e o f I')) :
    TableAction K (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f H') := by
  have same := particle_mean_area (Q:=Q) (e:=e) (o:=o) (f:=f) eq
  exact particle_turns_action w kc lp two three ph
    (fun x y u v _ xu yv => (hs_action_linear w kc lp act).1 ((same x u).mp xu) ((same y v).mp yv))


/-- Composition of three maps depends only on the section graphs. -/
theorem particle_mean_order {e o f : X} {Q : X → X → Prop}
    (ha : Equivalent H' A') (ib : Equivalent I' B') (jc : Equivalent J' C') :
    (∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
       AreaOutput Q e o f J' x p) ↔
    (∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
       AreaOutput Q e o f C' x p) := by
  have h := particle_mean_area (Q:=Q) (e:=e) (o:=o) (f:=f) ha
  have i := particle_mean_area (Q:=Q) (e:=e) (o:=o) (f:=f) ib
  have j := particle_mean_area (Q:=Q) (e:=e) (o:=o) (f:=f) jc
  exact ⟨fun rule x u p xu up =>
    (j x p).mp (rule x u p ((i x u).mpr xu) ((h u p).mpr up)),
    fun rule x u p xu up => (j x p).mpr (rule x u p ((i x u).mp xu) ((h u p).mp up))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanProduct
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

/-- The representing quadratic for the product acquires two
    factors when its two inputs acquire one each. -/
theorem particle_mean_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (rd : Aligned Q e d)
    (closed : (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p)) :
    (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' (SectionScale Q e o d H') ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f D' x p) := by
  obtain ⟨I',pi,ih,D',pd,rule⟩ := closed
  have scale := (particle_power_space w kc lp r).2.1.1
  refine ⟨_,scale d _ rd pi,section_scale (R:=R') (F:=I') (G:=H') (a:=d) ih,
    _,scale d _ rd (scale d _ rd pd),?_⟩
  intro x v q xv vq
  obtain ⟨u,xu,_⟩ := particle_area_total w kc two three pi x
  obtain ⟨p,up,_⟩ := particle_area_total w kc two three ph u
  obtain ⟨_,dp,dl⟩ := particle_closure_twice w kc lp two three ph pi rd xu up xv vq
  exact particle_closure_scale w (particle_closure_scale w (rule x u p xu up) dp) dl


/-- If a scaled product gives the scaled third member, its
    unscaled product is represented by an actual quadratic too. -/
theorem particle_mean_descend (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) {H' I' J' R' : X → X → Prop} {s : X} :
    let valid := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    cycle H' I' J' → Aligned Q e s →
    read (scale s H') (scale s I') (scale s J') → valid H' := by
  intro valid cycle read scale
  rintro ⟨ph,pi,pj,ih,_⟩ rs ⟨act,rule⟩
  have live := particle_mean_nonzero w kc lp two three ph rs act
  obtain ⟨v,rv,_,_,_,vs,_⟩ := am_inverse w rs live
  have rescale := (particle_power_space w kc lp r).2.1.1
  refine ⟨ph,⟨I',pi,ih,_,rescale v _ rv (rescale v _ rv (rescale s _ rs pj)),?_⟩,s,rs,act⟩
  intro x u p xu up
  obtain ⟨y,xy,_⟩ := particle_area_total w kc two three (rescale s _ rs pi) x
  obtain ⟨q,yq,_⟩ := particle_area_total w kc two three (rescale s _ rs ph) y
  obtain ⟨_,sp,sl⟩ := particle_closure_twice w kc lp two three ph pi rs xu up xy yq
  exact particle_closure_scale w (particle_closure_scale w (rule x y q xy yq)
    (particle_reassociate w vs sl am_one_left)) (particle_reassociate w vs sp am_one_left)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanEntry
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

/-- In every quadratic, including singular ones, the mixed
    coefficient is the first diagonal entry of the area map. -/
theorem particle_mean_entry (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H')
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (eu : AreaOutput Q e o f H' e u) : wa Q e f o u f j := by
  have basis := particle_primitive_basis w
  have law := an_group w
  obtain ⟨_,ii⟩ := law.reversible.toProbeSum.total i i
  obtain ⟨_,kk⟩ := law.reversible.toProbeSum.total k k
  obtain ⟨_,_,_,_,_,_,hit,ce,_,_,no,ac,_⟩ :=
    particle_area_build w kc ph ri rj rk fit ii kk basis.2.1 basis.2.2.2
      (am_one_right w rj) (am_zero_right w rj)
  have blank := (am_zero w no).mpr (.inr am_refl)
  have cj := law.single ((ag_rows w am_refl blank am_refl).mp ac)
    (law.reversible.toProbeSum.zero (ra_origin w) j).2
  exact wa_first w (ap_compat w ce (particle_area_unique w kc two three ph hit eu) am_refl cj)


/-- Compare the two area probes to recognize multiplication of
    a point, allowing the probe values themselves to vanish. -/
theorem particle_mean_point (w : rw_marked Q e o f M D₀ P)
    (ue : wa Q e f o u e i) (uf : wa Q e f o u f k)
    (ve : wa Q e f o v e p) (vf : wa Q e f o v f q)
    (mi : am_mul Q e o m i p) (mk : am_mul Q e o m k q) :
    am_mul Q e o m u v := by
  obtain ⟨y,mu,_⟩ := am_total w (ad_axis w mi) u
  obtain ⟨_,pi,_⟩ := (an_group w).inverse p
  have yv := frame_separates w (particle_primitive_basis w)
    (wa_read w (wa_scale w uf mu mk)) (wa_read w vf)
    (wa_other w (wa_flip w (wa_scale w ue mu mi) pi)) (wa_other w (wa_flip w ve pi))
  exact am_move w mu am_refl am_refl yv

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanColumns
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

/-- When the mixed term vanishes, the neighboring area map
    scales the two columns separately by the two squared gains. -/
theorem particle_mean_columns (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R') (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (ih : SectionMove R' I' H')
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o) (jo : SameRow Q j o)
    (eu : AreaOutput Q e o f H' e u) (fv : AreaOutput Q e o f H' f v)
    (ep : AreaOutput Q e o f I' e p) (fq : AreaOutput Q e o f I' f q) :
    am_mul Q e o m u p ∧ am_mul Q e o n v q := by
  have rm := am_closed w aa (ad_axis w aa)
  have rn := am_closed w bb (ad_axis w bb)
  obtain ⟨_,mi,_⟩ := am_total w rm i
  obtain ⟨_,nk,_⟩ := am_total w rn k
  have other := particle_rephase_fit w first second kr ab fr gr aa bb mi nk fit ih
  have uf := wa_compat w (particle_mean_entry w kc two three ph ri rj rk fit eu) am_refl am_refl jo
  have pf := wa_compat w (particle_mean_entry w kc two three pi (am_closed w mi ri)
    rj (am_closed w nk rk) other ep) am_refl am_refl jo
  have ve := particle_closure_polar w kc two three ph eu fv uf
  have qe := particle_closure_polar w kc two three pi ep fq pf
  obtain ⟨ei,fk⟩ := particle_tripod_ends w kc ph fit
  obtain ⟨es,ft⟩ := particle_tripod_ends w kc pi other
  obtain ⟨_,di,ue⟩ := particle_closure_diagonal w kc two three ph eu ei
  obtain ⟨_,ds,pe⟩ := particle_closure_diagonal w kc two three pi ep es
  obtain ⟨_,dk,vf⟩ := particle_closure_diagonal w kc two three ph fv fk
  obtain ⟨_,dt,qf⟩ := particle_closure_diagonal w kc two three pi fq ft
  exact ⟨particle_mean_point w ue uf pe pf (raq_cross w di mi ds) (am_zero_right w rm),
    particle_mean_point w ve vf qe qf (am_zero_right w rn) (raq_cross w dk nk dt)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanCross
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

/-- A product represented by any quadratic has equal cross
    readings in the two probe orders. No phase is used here. -/
theorem particle_mean_cross (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H')
    (pd : PowerSpace Q e o K r D')
    (compose : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f D' x p)
    (eu : AreaOutput Q e o f H' e u) (fv : AreaOutput Q e o f H' f v)
    (ep : AreaOutput Q e o f I' e p) (fq : AreaOutput Q e o f I' f q)
    (pv : wa Q e f o p v d) : wa Q e f o q u d := by
  obtain ⟨_,px,_⟩ := particle_area_total w kc two three ph p
  obtain ⟨_,qy,_⟩ := particle_area_total w kc two three ph q
  obtain ⟨_,di,_⟩ := (an_group w).inverse d
  have xf := particle_closure_polar w kc two three ph fv px (wa_flip w pv di)
  have ye := particle_closure_polar w kc two three pd (compose _ _ _ ep px) (compose _ _ _ fq qy) xf
  exact wa_flip w (particle_closure_polar w kc two three ph qy eu ye) (an_swap w di)


/-- If two column gains sum to minus one, the cross equality
    forces the original area to vanish. -/
theorem particle_mean_collapse (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (mu : am_mul Q e o m u p) (nv : am_mul Q e o n v q)
    (cross : ∀ d, wa Q e f o p v d → wa Q e f o q u d) : wa Q e f o u v o := by
  obtain ⟨d,uv⟩ := wa_total w u v
  obtain ⟨b,db,_⟩ := (an_group w).inverse d
  obtain ⟨x,md,_⟩ := am_total w (ad_axis w mu) d
  obtain ⟨y,nb,_⟩ := am_total w (ad_axis w nv) b
  obtain ⟨z,nd,_⟩ := am_total w (ad_axis w nv) d
  have yx := wa_unique w (wa_scale w (wa_flip w uv db) nv nb) (cross x (wa_scale w uv mu md))
  have zx := ag_distrib w db nd (am_move w nb am_refl am_refl yx) (am_zero_right w (ad_axis w nv))
  obtain ⟨l,gd,_⟩ := am_total w (ad_axis w (sign_unit w neg)) d
  have lo := (an_group w).single (ad_right w (an_group w) mn md nd gd) (an_swap w zx)
  have ng : ¬ SameRow Q g o := fun go =>
    am_one_live w ((am_zero w (sign_unit w neg)).mpr (.inl go))
  exact wa_compat w uv am_refl am_refl (((am_zero w gd).mp lo).resolve_left ng)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanDet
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

/-- Nonzero area follows already from a compact action at any
    scale. This excludes even a zero scale if it were proposed. -/
theorem particle_mean_det (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (eu : AreaOutput Q e o f H' e u) (fv : AreaOutput Q e o f H' f v)
    (rs : Aligned Q e s)
    (act : TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))) :
    ¬ wa Q e f o u v o := by
  intro uv
  obtain ⟨_,su,_⟩ := am_total w rs u
  obtain ⟨_,sv,_⟩ := am_total w rs v
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have blank := wa_flip w (wa_scale w (wa_flip w (wa_scale w uv su (am_zero_right w rs)) oo)
    sv (am_zero_right w rs)) oo
  obtain ⟨d,_,norm,_,all⟩ := particle_alternating_area w kc lp act
  obtain ⟨b,db,de⟩ := norm
  have hit := all _ _ _ _ _ _ (particle_closure_scale w eu su)
    (particle_closure_scale w fv sv) (wa_unit w) (am_one_right w (am_star_axis w db))
  exact am_one_live w ((am_zero w de).mpr (.inl (wa_unique w hit blank)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanLive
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

/-- With vanishing mean, product closure collapses the area of
    the two outputs. This implication makes no isometry assumption. -/
theorem particle_mean_singular (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R') (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ph : PowerSpace Q e o K r H') (blank : CyclicMean Q e o t x y z H' o)
    (closed : (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p))
    (eu : AreaOutput Q e o f H' e u) (fv : AreaOutput Q e o f H' f v) :
    wa Q e f o u v o := by
  obtain ⟨i,j,k,ri,rj,rk,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  have jo := am_rev ((mixed H' i j k ph ri rj rk fit o).mp blank)
  obtain ⟨I',pi,ih,D',pd,compose⟩ := closed
  obtain ⟨_,ep,_⟩ := particle_area_total w kc two three pi e
  obtain ⟨_,fq,_⟩ := particle_area_total w kc two three pi f
  obtain ⟨mu,nv⟩ := particle_mean_columns w kc two three first second kr ab fr gr aa bb
    ph pi ih ri rj rk fit jo eu fv ep fq
  exact particle_mean_collapse w neg mn mu nv
    (fun _ => particle_mean_cross w kc two three ph pd compose eu fv ep fq)


/-- Product closure and a kernel-preserving multiple of the area
    map force a live cyclic mean. No value for it has been prescribed. -/
theorem particle_mean_live (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R') (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ph : PowerSpace Q e o K r H')
    (closed : (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p))
    (act : ∃ s, Aligned Q e s ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))) :
    ¬ CyclicMean Q e o t x y z H' o := by
  intro blank
  obtain ⟨_,rs,ck⟩ := act
  obtain ⟨_,eu,_⟩ := particle_area_total w kc two three ph e
  obtain ⟨_,fv,_⟩ := particle_area_total w kc two three ph f
  exact particle_mean_det w kc lp eu fv rs ck
    (particle_mean_singular w kc two three neg mn first second kr ab fr gr aa bb mixed
      ph blank closed eu fv)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanNormalize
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

/-- The inverse of the observed mean is the only multiplier
    giving unit mean. The zero multiplier is included in this test. -/
theorem particle_mean_inverse (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (means : ∀ H', PowerSpace Q e o K r H' → ∃ j, Aligned Q e j ∧
      ∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b)
    (ph : PowerSpace Q e o K r H')
    (mj : CyclicMean Q e o t x y z H' j)
    (nj : ¬ SameRow Q j o) (vj : am_mul Q e o v j e)
    (b : X) (rb : Aligned Q e b) :
    CyclicMean Q e o t x y z (SectionScale Q e o b H') e ↔ SameRow Q b v := by
  constructor
  · intro unit
    obtain ⟨c,bj,_⟩ := am_total w rb j
    obtain ⟨_,_,row⟩ := means _ ((particle_power_space w kc lp r).2.1.1 b _ rb ph)
    have ce := am_trans ((row c).mp (times H' j b c mj bj)) (am_rev ((row e).mp unit))
    exact particle_action_cancel w nj (am_move w bj am_refl am_refl ce) vj
  exact fun eq => times _ j b e mj (am_move w vj (am_rev eq) am_refl am_refl)


/-- A verified inverse transports both comparisons to a
    representative of unit mean. -/
theorem particle_mean_adjust (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    let valid := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    ∀ H' j v, valid H' → CyclicMean Q e o t x y z H' j → am_mul Q e o v j e →
      passes (scale v H') := by
  intro scale valid passes H' j v
  rintro ⟨ph,closed,act⟩ mj vj
  have rv := ad_axis w vj
  have jv := am_reverse w vj
  have rj := ad_axis w jv
  have nj : ¬ SameRow Q j o := fun h => am_one_live w ((am_zero w vj).mpr (.inr h))
  have rescale := (particle_power_space w kc lp r).2.1.1
  have pv := rescale v _ rv ph
  obtain ⟨s,rs,ck⟩ := act
  have ns := particle_mean_nonzero w kc lp two three ph rs ck
  obtain ⟨a,sj,_⟩ := am_total w rs j
  have ra := am_closed w sj rj
  have na : ¬ SameRow Q a o := fun ao => ((am_zero w sj).mp ao).elim ns nj
  have av := am_compose w sj jv (am_one_right w rs)
  have eq := particle_mean_scale w rv av H'
  exact ⟨pv,times H' j v e mj vj,particle_mean_product w kc lp two three ph rv closed,
    a,ra,na,(particle_mean_action w kc lp two three (rescale a _ ra pv) eq ck).1⟩


/-- Derive both live quantities before taking any inverse. No
    conclusion from the unit-mean classification enters this proof. -/
theorem particle_mean_normalize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R') (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (means : ∀ H', PowerSpace Q e o K r H' → ∃ j, Aligned Q e j ∧
      ∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    let valid := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    ∀ H', valid H' → ∃ j v, Aligned Q e j ∧ ¬ SameRow Q j o ∧ Aligned Q e v ∧ ¬ SameRow Q v o ∧
      am_mul Q e o v j e ∧ (∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j) ∧
      (∀ b, Aligned Q e b → (CyclicMean Q e o t x y z (scale b H') e ↔ SameRow Q b v)) ∧
      passes (scale v H') := by
  intro scale valid passes H' hit
  obtain ⟨ph,closed,act⟩ := hit
  have live := particle_mean_live w kc lp two three neg mn first second kr ab fr gr aa bb mixed ph closed act
  obtain ⟨j,rj,row⟩ := means H' ph
  have nj : ¬ SameRow Q j o := fun jo => live ((row o).mpr (am_rev jo))
  have mj := (row j).mpr am_refl
  obtain ⟨v,rv,nv,_,_,vj,_⟩ := am_inverse w rj nj
  exact ⟨j,v,rj,nj,rv,nv,vj,row,
    particle_mean_inverse w kc lp means times ph mj nj vj,
    particle_mean_adjust w kc lp two three times H' j v ⟨ph,closed,act⟩ mj vj⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanOrder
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

/-- Transport uniqueness of one product scale through any
    rescaling by v with v j = 1. Both directions are needed. -/
theorem particle_mean_change (w : rw_marked Q e o f M D₀ P)
    (vj : am_mul Q e o v j e) (sv : am_mul Q e o s v u)
    (H' I' J' : X → X → Prop) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    (∀ b, Aligned Q e b → ¬ SameRow Q b o →
      (returns b (scale v H') (scale v I') (scale v J') ↔ SameRow Q b s)) →
    ∀ q, Aligned Q e q → ¬ SameRow Q q o → (returns q H' I' J' ↔ SameRow Q q u) := by
  intro scale returns old q rq nq
  have nv : ¬ SameRow Q v o := fun h => am_one_live w ((am_zero w vj).mpr (.inl h))
  have nj : ¬ SameRow Q j o := fun h => am_one_live w ((am_zero w vj).mpr (.inr h))
  obtain ⟨b,qj,_⟩ := am_total w rq j
  have rb := am_closed w qj (ad_axis w (am_reverse w vj))
  have nb : ¬ SameRow Q b o := fun h => ((am_zero w qj).mp h).elim nq nj
  have bv := am_compose w qj (am_reverse w vj) (am_one_right w rq)
  have eq : SameRow Q b s ↔ SameRow Q q u :=
    ⟨fun h => am_congr w bv sv h am_refl,
     fun h => particle_action_cancel w nv (am_move w bv am_refl am_refl h) sv⟩
  have rep := particle_mean_scale w (ad_axis w vj) bv
  have moved := particle_mean_order (Q:=Q) (e:=e) (o:=o) (f:=f) (rep H') (rep I') (rep J')
  exact moved.symm.trans ((old b rb nb).trans eq)


/-- A product at multiplier one is precisely the original product. -/
theorem particle_mean_unit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J') :
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    returns e H' I' J' ↔
    (∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p) := by
  intro returns
  exact particle_mean_order (particle_mean_identity w kc ph) (particle_mean_identity w kc pi)
    (particle_mean_identity w kc pj)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanTurn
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

/-- Each of the three products selects the same multiplier on
    the original graph. The map agrees everywhere with the one
    measured in the unit-mean calculation. -/
theorem particle_mean_turn (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let mix := fun (s : X) (H' : X → X → Prop) =>
      (∀ u v, maps s H' e u → maps s H' f v →
        F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
          am_star Q e o s k ∧ am_mul Q e o k k l ∧
          NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
      (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
      (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    (∀ H', passes H' →
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (maps s H') ∧ TableAction L (maps s H') ∧
        am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s H' ∧
        ∀ I' J', PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
      SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
          ∀ u, Aligned Q e u → ¬ SameRow Q u o →
            (returns u H' I' J' ↔ SameRow Q u s) ∧
            (returns u I' J' H' ↔ SameRow Q u s) ∧
            (returns u J' H' I' ↔ SameRow Q u s)) →
    ∀ H' I' J' j v, cycle H' I' J' → am_mul Q e o v j e → passes (scale v H') →
    ∃ s u, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      Aligned Q e u ∧ ¬ SameRow Q u o ∧ am_mul Q e o s v u ∧ am_mul Q e o u j s ∧
      TableAction K (maps u H') ∧ TableAction L (maps u H') ∧
      Equivalent (maps u H') (maps s (scale v H')) ∧
      am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s (scale v H') ∧
      ∀ q, Aligned Q e q → ¬ SameRow Q q o →
      (returns q H' I' J' ↔ SameRow Q q u) ∧
      (returns q I' J' H' ↔ SameRow Q q u) ∧
      (returns q J' H' I' ↔ SameRow Q q u) := by
  intro scale cycle passes maps mix returns old H' I' J' j v
  rintro ⟨ph,pi,pj,ih,ji,hj⟩ vj pass
  have rv := ad_axis w vj
  have nv : ¬ SameRow Q v o := fun h => am_one_live w ((am_zero w vj).mpr (.inl h))
  obtain ⟨s,rs,ns,sz,act,_,ss,sd,weight,all⟩ := old _ pass
  obtain ⟨u,sv,_⟩ := am_total w rs v
  have ru := am_closed w sv rv
  have nu : ¬ SameRow Q u o := fun h => ((am_zero w sv).mp h).elim ns nv
  have uj := am_compose w sv vj (am_one_right w rs)
  have rescale := (particle_power_space w kc lp r).2.1.1
  have eq : Equivalent (scale u H') (scale s (scale v H')) :=
    fun x y => (particle_mean_scale w rv sv H' x y).symm
  obtain ⟨ck,cl⟩ := particle_mean_action w kc lp two three (rescale u _ ru ph) eq act
  have laws := all _ _ (rescale v _ rv pi) (rescale v _ rv pj)
    (section_scale (F:=I') (G:=H') (R:=R') (a:=v) ih)
    (section_scale (F:=J') (G:=I') (R:=R') (a:=v) ji)
    (section_scale (F:=H') (G:=J') (R:=R') (a:=v) hj)
  refine ⟨s,u,rs,ns,sz,ru,nu,sv,uj,ck,cl,particle_mean_area eq,ss,sd,weight,?_⟩
  intro q rq nq
  exact ⟨particle_mean_change w vj sv H' I' J' (fun b rb nb => (laws b rb nb).1) q rq nq,
    particle_mean_change w vj sv I' J' H' (fun b rb nb => (laws b rb nb).2.1) q rq nq,
    particle_mean_change w vj sv J' H' I' (fun b rb nb => (laws b rb nb).2.2) q rq nq⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanCompare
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

/-- The two weak tests, the ability to normalize into the
    previously classified family, and exact composition at some
    scale give the same solutions. Exact composition at the
    original scale fixes the cyclic mean itself. -/
theorem particle_mean_compare (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (means : ∀ H', PowerSpace Q e o K r H' → ∃ j, Aligned Q e j ∧
      ∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let mix := fun (s : X) (H' : X → X → Prop) =>
      (∀ u v, maps s H' e u → maps s H' f v →
        F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
          am_star Q e o s k ∧ am_mul Q e o k k l ∧
          NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
      (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
      (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    let valid := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    (∀ H', valid H' → ∃ j v, Aligned Q e j ∧ ¬ SameRow Q j o ∧ Aligned Q e v ∧ ¬ SameRow Q v o ∧
      am_mul Q e o v j e ∧ (∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j) ∧
      (∀ b, Aligned Q e b → (CyclicMean Q e o t x y z (scale b H') e ↔ SameRow Q b v)) ∧
      passes (scale v H')) →
    (∀ H' I' J' j v, cycle H' I' J' → am_mul Q e o v j e → passes (scale v H') →
    ∃ s u, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      Aligned Q e u ∧ ¬ SameRow Q u o ∧ am_mul Q e o s v u ∧ am_mul Q e o u j s ∧
      TableAction K (maps u H') ∧ TableAction L (maps u H') ∧
      Equivalent (maps u H') (maps s (scale v H')) ∧
      am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s (scale v H') ∧
      ∀ q, Aligned Q e q → ¬ SameRow Q q o →
      (returns q H' I' J' ↔ SameRow Q q u) ∧
      (returns q I' J' H' ↔ SameRow Q q u) ∧
      (returns q J' H' I' ↔ SameRow Q q u)) →
    ∀ H' I' J', cycle H' I' J' →
      (valid H' ↔ ∃ v, Aligned Q e v ∧ passes (scale v H')) ∧
      (valid H' ↔ ∃ u, Aligned Q e u ∧ read (scale u H') (scale u I') (scale u J')) ∧
      (read H' I' J' ↔ valid H' ∧ ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e) ∧
      (valid H' → ∃ j v, Aligned Q e j ∧ ¬ SameRow Q j o ∧ Aligned Q e v ∧ ¬ SameRow Q v o ∧
        am_mul Q e o v j e ∧ (∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j) ∧
        (∀ b, Aligned Q e b → (CyclicMean Q e o t x y z (scale b H') e ↔ SameRow Q b v)) ∧
        passes (scale v H') ∧
        ∃ s u, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
          Aligned Q e u ∧ ¬ SameRow Q u o ∧ am_mul Q e o s v u ∧ am_mul Q e o u j s ∧
          TableAction K (maps u H') ∧ TableAction L (maps u H') ∧
          Equivalent (maps u H') (maps s (scale v H')) ∧
          am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s (scale v H') ∧
          ∀ q, Aligned Q e q → ¬ SameRow Q q o →
          (returns q H' I' J' ↔ SameRow Q q u) ∧
          (returns q I' J' H' ↔ SameRow Q q u) ∧
          (returns q J' H' I' ↔ SameRow Q q u)) := by
  intro scale cycle passes maps mix returns valid read normalize turn H' I' J' orbit
  have ph := orbit.1
  have pi := orbit.2.1
  have pj := orbit.2.2.1
  have exactAt : ∀ j v, am_mul Q e o v j e → passes (scale v H') →
      ∃ u, Aligned Q e u ∧ read (scale u H') (scale u I') (scale u J') := by
    intro j v vj selected
    obtain ⟨_,u,_,_,_,ru,nu,_,_,ck,_,_,_,_,_,laws⟩ := turn H' I' J' j v orbit vj selected
    exact ⟨u,ru,ck,(laws u ru nu).1.mpr am_refl⟩
  have scaled : valid H' ↔ ∃ u, Aligned Q e u ∧ read (scale u H') (scale u I') (scale u J') := by
    constructor
    · intro hit
      obtain ⟨_,_,_,_,_,_,vj,_,_,pass⟩ := normalize H' hit
      exact exactAt _ _ vj pass
    rintro ⟨u,ru,exact'⟩
    exact particle_mean_descend w kc lp two three orbit ru exact'
  refine ⟨?_,scaled,?_,?_⟩
  · constructor
    · intro hit
      obtain ⟨_,v,_,_,rv,_,_,_,_,pass⟩ := normalize H' hit
      exact ⟨v,rv,pass⟩
    rintro ⟨v,rv,pass⟩
    obtain ⟨j,_,row⟩ := means H' ph
    obtain ⟨b,vj,_⟩ := am_total w rv j
    obtain ⟨_,_,other⟩ := means _ pass.1
    have be := am_trans ((other b).mp (times _ _ _ _ ((row j).mpr am_refl) vj))
      (am_rev ((other e).mp pass.2.1))
    exact scaled.mpr (exactAt j v (am_move w vj am_refl am_refl be) pass)
  · have identity := particle_mean_unit w kc ph pi pj
    have space := (particle_power_space w kc lp r).2.1.1
    have rep := particle_mean_identity w kc ph
    constructor
    · rintro ⟨action,eq⟩
      have ke := (particle_mean_action w kc lp two three (space e _ am_unit ph) rep action).1
      have hit := scaled.mpr ⟨e,am_unit,ke,identity.mpr eq⟩
      obtain ⟨j,v,_,_,_,_,vj,row,_,pass⟩ := normalize H' hit
      obtain ⟨s,u,_,_,sz,_,_,_,uj,_,_,_,_,_,_,laws⟩ := turn H' I' J' j v orbit vj pass
      have eu := (laws e am_unit (am_one_live w)).1.mp (identity.mpr eq)
      have js := am_congr w am_one_left uj eu am_refl
      exact ⟨hit,j,(row j).mpr am_refl,am_move w sz (am_rev js) am_refl am_refl⟩
    rintro ⟨hit,c,mc,cz⟩
    obtain ⟨j,v,_,_,_,_,vj,row,_,pass⟩ := normalize H' hit
    obtain ⟨s,u,_,_,sz,_,_,sv,_,ck,_,_,_,_,_,laws⟩ := turn H' I' J' j v orbit vj pass
    have nz : ¬ SameRow Q Z o := fun h => am_one_live w ((am_zero w sz).mpr (.inr h))
    have sj := am_trans (particle_action_cancel w nz sz cz) ((row c).mp mc)
    have eu := am_congr w (am_reverse w vj) sv (am_rev sj) am_refl
    have rep' : Equivalent H' (scale u H') := by
      intro x y
      constructor
      · exact fun xy => ⟨y,xy,am_move w am_one_left eu am_refl am_refl⟩
      rintro ⟨i,xi,ui⟩
      exact (rep x y).mp ⟨i,xi,am_move w ui (am_rev eu) am_refl am_refl⟩
    exact ⟨(particle_mean_action w kc lp two three ph rep' ck).1,
      identity.mp ((laws e am_unit (am_one_live w)).1.mpr eu)⟩
  intro hit
  obtain ⟨j,v,rj,nj,rv,nv,vj,row,only,pass⟩ := normalize H' hit
  exact ⟨j,v,rj,nj,rv,nv,vj,row,only,pass,turn H' I' J' j v orbit vj pass⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanExact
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

/-- Testing the unscaled maps directly is equivalent to
    testing the classified graph after multiplication by the
    critical gap. No adjustable multiplier remains. -/
theorem particle_mean_exact (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rz : Aligned Q e Z)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let mix := fun (s : X) (H' : X → X → Prop) =>
      (∀ u v, maps s H' e u → maps s H' f v →
        F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
          am_star Q e o s k ∧ am_mul Q e o k k l ∧
          NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
      (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
      (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    let valid := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    (∀ H' I' J', cycle H' I' J' →
      (valid H' ↔ ∃ v, Aligned Q e v ∧ passes (scale v H')) ∧
      (valid H' ↔ ∃ u, Aligned Q e u ∧ read (scale u H') (scale u I') (scale u J')) ∧
      (read H' I' J' ↔ valid H' ∧ ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e) ∧
      (valid H' → ∃ j v, Aligned Q e j ∧ ¬ SameRow Q j o ∧ Aligned Q e v ∧ ¬ SameRow Q v o ∧
        am_mul Q e o v j e ∧ (∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j) ∧
        (∀ b, Aligned Q e b → (CyclicMean Q e o t x y z (scale b H') e ↔ SameRow Q b v)) ∧
        passes (scale v H') ∧
        ∃ s u, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
          Aligned Q e u ∧ ¬ SameRow Q u o ∧ am_mul Q e o s v u ∧ am_mul Q e o u j s ∧
          TableAction K (maps u H') ∧ TableAction L (maps u H') ∧
          Equivalent (maps u H') (maps s (scale v H')) ∧
          am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s (scale v H') ∧
          ∀ q, Aligned Q e q → ¬ SameRow Q q o →
          (returns q H' I' J' ↔ SameRow Q q u) ∧
          (returns q I' J' H' ↔ SameRow Q q u) ∧
          (returns q J' H' I' ↔ SameRow Q q u))) →
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔ passes (scale Z H'))) := by
  intro scale cycle passes maps mix returns valid read all H' I' J' orbit
  obtain ⟨test,_,law,complete⟩ := all H' I' J' orbit
  constructor
  · intro hit
    obtain ⟨ok,j,mj,jz⟩ := law.mp hit
    exact particle_mean_adjust w kc lp two three times H' j Z ok mj (am_reverse w jz)
  intro pass
  have ok := test.mpr ⟨Z,rz,pass⟩
  obtain ⟨j,v,_,_,_,_,vj,row,only,_⟩ := complete ok
  have zv := (only Z rz).mp pass.2.1
  exact law.mpr ⟨ok,j,(row j).mpr am_refl,am_move w (am_reverse w vj) am_refl (am_rev zv) am_refl⟩


/-- A fixed live multiplier can be canceled from the two full
    graphs. Equality of names is never needed. -/
theorem particle_mean_cancel (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (rz : Aligned Q e Z) (nz : ¬ SameRow Q Z o)
    (eq : Equivalent (SectionScale Q e o Z H') (SectionScale Q e o Z I')) :
    Equivalent H' I' := by
  intro x y
  obtain ⟨_,zy,_⟩ := am_total w rz y
  constructor
  · intro h
    obtain ⟨_,xi,zi⟩ := (eq x _).mp ⟨y,h,zy⟩
    exact particle_section_rows w kc pi.1 xi ((am_cancel w nz zi zy).mpr am_refl)
  intro h
  obtain ⟨_,xi,zi⟩ := (eq x _).mpr ⟨y,h,zy⟩
  exact particle_section_rows w kc ph.1 xi ((am_cancel w nz zi zy).mpr am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanSixth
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

/-- A first endpoint of squared norm one sixth is carried
    by the critical gap to one of squared norm one half. -/
theorem particle_mean_sixth (w : rw_marked Q e o f M D₀ P)
    (norm : NormAt Q e o Z t) (ri : Aligned Q e i) (zi : am_mul Q e o Z i c) :
    (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
    (∃ n, NormAt Q e o c n ∧ am_mul Q e o r n e) := by
  constructor
  · rintro ⟨n,h,ni,tn,rh⟩
    obtain ⟨_,nc⟩ := scalar_norm w (am_closed w zi ri)
    have eq := am_congr w (norm_mul w norm ni zi nc) tn am_refl am_refl
    obtain ⟨u,cu,prod⟩ := nc
    exact ⟨h,⟨u,cu,am_move w prod am_refl am_refl eq⟩,rh⟩
  rintro ⟨h,nc,rh⟩
  obtain ⟨n,ni⟩ := scalar_norm w ri
  exact ⟨n,h,ni,norm_mul w norm ni zi nc,rh⟩


/-- The gap is skew. Its conjugation reverses the sign that
    related the two endpoints in the unit-mean calculation. -/
theorem particle_mean_star (w : rw_marked Q e o f M D₀ P)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b Z a)
    (norm : NormAt Q e o Z t) (nz : ¬ SameRow Q Z o)
    (ri : Aligned Q e i) (zi : am_mul Q e o Z i c) (zk : am_mul Q e o Z k q) :
    am_star Q e o i k ↔ ∃ u, am_star Q e o c u ∧ IntrinsicSum Q u q o := by
  obtain ⟨v,zv,_⟩ := norm
  obtain ⟨_,sum⟩ := (an_group w).reversible.toProbeSum.total Z v
  have line := (particle_factor_six w phases).2.1
  have zero := (residual_line w (ad_axis w phases.2.2) phases.2.1 gap zv sum).mpr line
  have opp := (ag_rows w am_refl am_refl zero).mp sum
  have rv := am_star_axis w (am_star_rev w zv)
  constructor
  · intro ik
    obtain ⟨u,vk,_⟩ := am_total w rv k
    exact ⟨u,ac_star_product w zv ik zi vk,ad_right w (an_group w) (an_swap w opp) vk zk am_zero_left⟩
  rintro ⟨u,cu,uq⟩
  obtain ⟨j,_,ij,_⟩ := am_star_total w ri
  obtain ⟨_,vj,_⟩ := am_total w rv j
  obtain ⟨_,zj,_⟩ := am_total w (ad_axis w zi) j
  have eu := am_star_congr w (ac_star_product w zv ij zi vj) cu am_refl
  have eq := ad_right w (an_group w) (an_swap w opp)
    (am_move w vj am_refl am_refl eu) zj am_zero_left
  exact am_star_move w ij am_refl ((am_cancel w nz zj zk).mpr (an_unique w eq uq))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanEquation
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

/-- The exact, unscaled maps are characterized by their three
    measurements. The two endpoints are conjugates and the mean
    is the inverse gap. The converse applies to every full cycle. -/
theorem particle_mean_equation (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b Z a)
    (norm : NormAt Q e o Z t) (rz : Aligned Q e Z) (nz : ¬ SameRow Q Z o)
    (means : ∀ H', PowerSpace Q e o K r H' → ∃ j, Aligned Q e j ∧
      ∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    (∀ H', passes H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) →
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔ passes (scale Z H'))) →
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) := by
  intro scale cycle passes read test exacts H' I' J' orbit
  have ph := orbit.1
  have ps := (particle_power_space w kc lp r).2.1.1 Z H' rz ph
  constructor
  · intro hit
    have pass := (exacts H' I' J' orbit).mp hit
    obtain ⟨_,unit,c,q,u,n,⟨i,ei,zi⟩,⟨k,fk,zk⟩,cu,uq,cn,rn⟩ := (test _).mp pass
    have ri := particle_section_aligned w kc ph.1 ei
    have ik := (particle_mean_star w phases gap norm nz ri zi zk).mpr ⟨u,cu,uq⟩
    have size := (particle_mean_sixth w norm ri zi).mpr ⟨n,⟨u,cu,cn⟩,rn⟩
    obtain ⟨j,_,row⟩ := means H' ph
    have mj := (row j).mpr am_refl
    obtain ⟨_,_,other⟩ := means _ ps
    obtain ⟨d,zj,_⟩ := am_total w rz j
    have de := am_trans ((other d).mp (times _ _ _ _ mj zj)) (am_rev ((other e).mp unit))
    exact ⟨i,j,k,ei,fk,mj,am_reverse w (am_move w zj am_refl am_refl de),ik,size⟩
  rintro ⟨i,j,k,ei,fk,mj,jz,ik,size⟩
  obtain ⟨c,zi,_⟩ := am_total w rz i
  obtain ⟨q,zk,_⟩ := am_total w rz k
  have ri := am_star_axis w ik
  obtain ⟨u,cu,uq⟩ := (particle_mean_star w phases gap norm nz ri zi zk).mp ik
  obtain ⟨n,⟨v,cv,cn⟩,rn⟩ := (particle_mean_sixth w norm ri zi).mp size
  have vu := am_star_congr w cv cu am_refl
  exact (exacts H' I' J' orbit).mpr ((test _).mpr
    ⟨ps,times _ _ _ _ mj (am_reverse w jz),c,q,u,n,⟨i,ei,zi⟩,⟨k,fk,zk⟩,cu,uq,
      am_move w cn am_refl vu am_refl,rn⟩)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanGraph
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

/-- The other two graphs are determined once the first is
    known. Totality of the rotation suffices. -/
theorem particle_mean_next (kr : TableAction K R')
    (ih : SectionMove R' I' H') (ba : SectionMove R' B' A')
    (ha : Equivalent H' A') : Equivalent I' B' := by
  intro x s
  obtain ⟨y,xy⟩ := kr.total x
  exact (ih xy s).trans ((ha y s).trans (ba xy s).symm)


theorem particle_mean_graph (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (norm : NormAt Q e o Z t) (rz : Aligned Q e Z) (nz : ¬ SameRow Q Z o)
    (kr : TableAction K R')
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    (∀ H', PowerSpace Q e o K r H' → ∃ I' J', cycle H' I' J') →
    (∀ i, (∃ n, NormAt Q e o i n ∧ am_mul Q e o r n e) ↔
      ∃ H', passes H' ∧ H' e i ∧ ∀ I', passes I' → I' e i → Equivalent H' I') →
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔ passes (scale Z H'))) →
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
      ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
        ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
          Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') := by
  intro scale cycle passes read cycles graphs exacts equation i
  constructor
  · intro size
    obtain ⟨n,h,⟨k,ik,prod⟩,tn,rh⟩ := size
    have ri := am_star_axis w ik
    have rk := am_star_axis w (am_star_rev w ik)
    obtain ⟨j,rj,_,_,_,jz,_⟩ := am_inverse w rz nz
    obtain ⟨H',span,power,fit⟩ := (particle_block_realize w kc two three).2.1 i j k ri rj rk
    have ph : PowerSpace Q e o K r H' := ⟨span,power⟩
    obtain ⟨ei,fk⟩ := particle_tripod_ends w kc ph fit
    have mj := (mixed H' i j k ph ri rj rk fit j).mpr am_refl
    obtain ⟨I',J',orbit⟩ := cycles H' ph
    have good := (equation H' I' J' orbit).mpr
      ⟨i,j,k,ei,fk,mj,jz,ik,n,h,⟨k,ik,prod⟩,tn,rh⟩
    refine ⟨H',I',J',orbit,good,ei,?_⟩
    intro A' B' C' other hit ai
    obtain ⟨c,zi,_⟩ := am_total w rz i
    have half := (particle_mean_sixth w norm ri zi).mp ⟨n,h,⟨k,ik,prod⟩,tn,rh⟩
    obtain ⟨_,_,_,only⟩ := (graphs c).mp half
    have eq := only _ ((exacts H' I' J' orbit).mp good) ⟨i,ei,zi⟩
    have eq' := only _ ((exacts A' B' C' other).mp hit) ⟨i,ai,zi⟩
    have ha := particle_mean_cancel w kc ph other.1 rz nz
      (fun x y => (eq x y).symm.trans (eq' x y))
    have ib := particle_mean_next kr orbit.2.2.2.1 other.2.2.2.1 ha
    exact ⟨ha,ib,particle_mean_next kr orbit.2.2.2.2.1 other.2.2.2.2.1 ib⟩
  rintro ⟨H',I',J',orbit,hit,ei,_⟩
  obtain ⟨_,_,_,ea,_,_,_,_,n,h,⟨v,av,nv⟩,tn,rh⟩ := (equation H' I' J' orbit).mp hit
  have ai := particle_section_single w kc two three orbit.1.1 ea ei
  exact ⟨n,h,⟨v,am_star_move w av ai am_refl,am_move w nv ai am_refl am_refl⟩,tn,rh⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanStep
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

/-- A nonzero first endpoint distinguishes the two inputs and
    its own successor on either input. The endpoint rotates by
    the square of the critical phase. -/
theorem particle_mean_step (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R') (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (nm : ¬ SameRow Q m o) (me : ¬ SameRow Q m e)
    (low : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o F' H' x) H')
    (high : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o G' H' x) H')
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (ih : SectionMove R' I' H') (ei : H' e i) (ni : ¬ SameRow Q i o) :
    let apart := fun (H' I' : X → X → Prop) =>
      (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
    ∃ c, I' e c ∧ am_mul Q e o m i c ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q i c ∧ apart H' I' := by
  intro apart
  obtain ⟨h,j,k,_,_,_,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  obtain ⟨c,mh,_⟩ := am_total w (am_closed w aa (ad_axis w aa)) h
  obtain ⟨_,nk,_⟩ := am_total w (am_closed w bb (ad_axis w bb)) k
  have other := particle_rephase_fit w first second kr ab fr gr aa bb mh nk fit ih
  have hi := particle_section_single w kc two three ph.1 (particle_tripod_ends w kc ph fit).1 ei
  have mi := am_move w mh am_refl hi am_refl
  have ec := (particle_tripod_ends w kc pi other).1
  have nc : ¬ SameRow Q c o := fun co => ((am_zero w mi).mp co).elim nm ni
  have ic : ¬ SameRow Q i c :=
    fun eq => me (particle_action_cancel w ni mi (am_move w am_one_left am_refl am_refl eq))
  have separate : ∀ U', (∀ H', PowerSpace Q e o K r H' →
      Equivalent (OuterReading Q e o U' H' x) H') →
      ¬ ∀ a, Equivalent (OuterReading Q e o U' H' a) (OuterReading Q e o U' I' a) := by
    intro U' recovers same
    have ii := (recovers I' pi e i).mp ((same x e i).mp ((recovers H' ph e i).mpr ei))
    exact ic (particle_section_single w kc two three pi.1 ii ec)
  refine ⟨c,ec,mi,nc,ic,?_,separate _ low,separate _ high⟩
  intro D' same
  have basis := particle_primitive_basis w
  obtain ⟨a,b,ga,_,prod⟩ := (same e e i).mp ⟨e,i,(first e e).mpr basis.2.1,ei,am_one_left⟩
  exact ni ((am_zero w prod).mpr (.inl (ap_unique w ((second e a).mp ga) basis.2.2.2)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanSix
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

/-- Every exact triple yields six distinct two-input graphs.
    This conclusion uses no choice of an exchange representative. -/
theorem particle_mean_six (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R') (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (nm : ¬ SameRow Q m o) (me : ¬ SameRow Q m e)
    (low : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o F' H' x) H')
    (high : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o G' H' x) H') :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let apart := fun (H' I' : X → X → Prop) =>
      (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
        am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
        ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
        apart H' I' ∧ apart I' J' ∧ apart J' H') := by
  intro cycle read apart equation H' I' J' orbit hit
  obtain ⟨i,_,_,ei,_,_,_,_,n,h,ni,tn,rh⟩ := (equation H' I' J' orbit).mp hit
  have live : ¬ SameRow Q i o := by
    intro io
    have no := (norm_zero w ni).mpr io
    have ho := (am_zero w tn).mpr (.inr no)
    exact am_one_live w ((am_zero w rh).mpr (.inr ho))
  obtain ⟨ph,pi,pj,ih,ji,hj⟩ := orbit
  obtain ⟨c,ec,mi,nc,ic,hi⟩ := particle_mean_step w kc two three first second kr ab fr gr aa bb
    nm me low high ph pi ih ei live
  obtain ⟨p,ep,mc,np,cp,ij⟩ := particle_mean_step w kc two three first second kr ab fr gr aa bb
    nm me low high pi pj ji ec nc
  obtain ⟨_,eq,mp,_,pq,jh⟩ := particle_mean_step w kc two three first second kr ab fr gr aa bb
    nm me low high pj ph hj ep np
  have qi := particle_section_single w kc two three ph.1 eq ei
  exact ⟨i,c,p,ei,ec,ep,mi,mc,am_move w mp am_refl am_refl qi,live,nc,np,ic,cp,
    fun same => pq (am_trans same (am_rev qi)),hi,ij,jh⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanRotate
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

/-- Every exact product belongs to a full exact cycle. All
    three maps preserve the other face on the same inputs. -/
theorem particle_mean_rotate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kr : TableAction K R') (ks : TableAction K S')
    (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v i, R' x u → R' y v → wa Q e f o x y i → wa Q e f o u v i) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let mix := fun (s : X) (H' : X → X → Prop) =>
      (∀ u v, maps s H' e u → maps s H' f v →
        F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
          am_star Q e o s k ∧ am_mul Q e o k k l ∧
          NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
      (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
      (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    let valid := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    (∀ H' I' J', cycle H' I' J' →
      (valid H' ↔ ∃ v, Aligned Q e v ∧ passes (scale v H')) ∧
      (valid H' ↔ ∃ u, Aligned Q e u ∧ read (scale u H') (scale u I') (scale u J')) ∧
      (read H' I' J' ↔ valid H' ∧ ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e) ∧
      (valid H' → ∃ j v, Aligned Q e j ∧ ¬ SameRow Q j o ∧ Aligned Q e v ∧ ¬ SameRow Q v o ∧
        am_mul Q e o v j e ∧ (∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j) ∧
        (∀ b, Aligned Q e b → (CyclicMean Q e o t x y z (scale b H') e ↔ SameRow Q b v)) ∧
        passes (scale v H') ∧
        ∃ s u, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
          Aligned Q e u ∧ ¬ SameRow Q u o ∧ am_mul Q e o s v u ∧ am_mul Q e o u j s ∧
          TableAction K (maps u H') ∧ TableAction L (maps u H') ∧
          Equivalent (maps u H') (maps s (scale v H')) ∧
          am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s (scale v H') ∧
          ∀ q, Aligned Q e q → ¬ SameRow Q q o →
          (returns q H' I' J' ↔ SameRow Q q u) ∧
          (returns q I' J' H' ↔ SameRow Q q u) ∧
          (returns q J' H' I' ↔ SameRow Q q u))) →
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      read I' J' H' ∧ read J' H' I' ∧
      TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
      TableAction L (AreaOutput Q e o f J')) := by
  intro scale cycle passes maps mix returns valid read all H' I' J' orbit hit
  obtain ⟨_,_,test,complete⟩ := all H' I' J' orbit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,u,_,_,_,_,_,_,_,_,_,_,_,_,_,laws⟩ :=
    complete (test.mp hit).1
  obtain ⟨ph,pi,pj,ih,ji,hj⟩ := orbit
  obtain ⟨hi,ij,jh⟩ := laws e am_unit (am_one_live w)
  have eu := hi.mp ((particle_mean_unit w kc ph pi pj).mpr hit.2)
  obtain ⟨ki,li⟩ := particle_turns_cycle w kc lp two three kr ks inv area pi ih hit.1
  obtain ⟨kj,lj⟩ := particle_turns_cycle w kc lp two three kr ks inv area pj ji ki
  have lh := (particle_turns_cycle w kc lp two three kr ks inv area ph hj kj).2
  exact ⟨⟨ki,(particle_mean_unit w kc pi pj ph).mp (ij.mpr eu)⟩,
    ⟨kj,(particle_mean_unit w kc pj ph pi).mp (jh.mpr eu)⟩,lh,li,lj⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanWitness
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

/-- A normalized solution with unequal endpoints gives an
    unscaled exact triple, still with unequal endpoints. -/
theorem particle_mean_witness (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let mix := fun (s : X) (H' : X → X → Prop) =>
      (∀ u v, maps s H' e u → maps s H' f v →
        F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
          am_star Q e o s k ∧ am_mul Q e o k k l ∧
          NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
      (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
      (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    (∀ H', PowerSpace Q e o K r H' → ∃ I' J', cycle H' I' J') →
    (∀ H', passes H' →
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (maps s H') ∧ TableAction L (maps s H') ∧
        am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s H' ∧
        ∀ I' J', PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
      SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
          ∀ u, Aligned Q e u → ¬ SameRow Q u o →
            (returns u H' I' J' ↔ SameRow Q u s) ∧
            (returns u I' J' H' ↔ SameRow Q u s) ∧
            (returns u J' H' I' ↔ SameRow Q u s)) →
    (∃ H' i k, passes H' ∧ H' e i ∧ H' f k ∧ ¬ SameRow Q i k) →
    (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
      ¬ SameRow Q i k) := by
  intro cycle passes maps mix returns read cycles old
  rintro ⟨H',i,k,pass,ei,fk,diff⟩
  obtain ⟨I',J',ph,pi,pj,ih,ji,hj⟩ := cycles H' pass.1
  obtain ⟨s,rs,ns,_,ck,_,_,_,_,laws⟩ := old H' pass
  have rescale := (particle_power_space w kc lp r).2.1.1
  obtain ⟨c,si,_⟩ := am_total w rs i
  obtain ⟨q,sk,_⟩ := am_total w rs k
  exact ⟨SectionScale Q e o s H',SectionScale Q e o s I',SectionScale Q e o s J',c,q,
    ⟨rescale s _ rs ph,rescale s _ rs pi,rescale s _ rs pj,
      section_scale (R:=R') (F:=I') (G:=H') (a:=s) ih,
      section_scale (R:=R') (F:=J') (G:=I') (a:=s) ji,
      section_scale (R:=R') (F:=H') (G:=J') (a:=s) hj⟩,
    ⟨ck,(laws I' J' pi pj ih ji hj s rs ns).1.mpr am_refl⟩,⟨i,ei,si⟩,⟨k,fk,sk⟩,
    fun eq => diff ((am_cancel w ns si sk).mpr eq)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanFrame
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

/-- Obtain every intermediate premise from the earlier results in this frame. -/
theorem particle_mean_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (phaseGap : IntrinsicSum Q b Z a) (norm : NormAt Q e o Z t) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (td : am_mul Q e o t d e) (dp : IntrinsicSum Q d p e) (dl' : IntrinsicSum Q d l o)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mn : IntrinsicSum Q m n g) (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m)
    (prod : am_mul Q e o m n e) (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∃ x y z F' G' A' B' R' S',
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
      (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
      (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
      R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
      MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
      BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∃ Φ, ProductReading Q e o K L Φ ∧
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
        (∀ Φ, ProductReading Q e o K L Φ →
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
          (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
          (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
      (∀ H', PowerSpace Q e o K r H' →
        (Coupling Q e o t K (OuterReading Q e o F' H') ∧
          ∀ y, AxisWeight Q e o K L o (fun x z => OuterReading Q e o F' H' x y z)) ∧
        Equivalent (OuterReading Q e o F' H' x) H') ∧
      (∀ H', PowerSpace Q e o K r H' →
        (Coupling Q e o t K (OuterReading Q e o G' H') ∧
          ∀ y, AxisWeight Q e o K L e (fun x z => OuterReading Q e o G' H' x y z)) ∧
        Equivalent (OuterReading Q e o G' H' x) H') ∧
      (∀ H' I' d, PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
        ColumnPair Q e o K r H' H' d → ¬ SameRow Q d o →
        (¬ ∀ a, Equivalent (OuterReading Q e o F' H' a) (OuterReading Q e o G' I' a)) ∧
        (ColumnPair Q e o K r I' H' o →
          (¬ ∀ a, Equivalent (OuterReading Q e o F' H' a) (OuterReading Q e o F' I' a)) ∧
          (¬ ∀ a, Equivalent (OuterReading Q e o G' H' a) (OuterReading Q e o G' I' a)))) ∧
      let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
      let cycle := fun (H' I' J' : X → X → Prop) =>
        PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
        SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
      let passes := fun H' : X → X → Prop =>
        PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
        ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
          ∃ D', PowerSpace Q e o K r D' ∧
          ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
            AreaOutput Q e o f D' x p) ∧
        (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
          TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
      let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
      let mix := fun (s : X) (H' : X → X → Prop) =>
        (∀ u v, maps s H' e u → maps s H' f v →
          F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
            am_star Q e o s k ∧ am_mul Q e o k k l ∧
            NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
        (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
        (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
      let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
        ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
          AreaOutput Q e o f (SectionScale Q e o d J') x p
      let valid := fun H' : X → X → Prop =>
        PowerSpace Q e o K r H' ∧ (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
          ∃ D', PowerSpace Q e o K r D' ∧
          ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
            AreaOutput Q e o f D' x p) ∧
        (∃ s, Aligned Q e s ∧
          TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))
      let read := fun (H' I' J' : X → X → Prop) =>
        TableAction K (AreaOutput Q e o f H') ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
      let apart := fun (H' I' : X → X → Prop) =>
        (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
        (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
        (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
      (∀ H', PowerSpace Q e o K r H' → ∃ I' J', cycle H' I' J') ∧
      (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
        ¬ SameRow Q i k) ∧
      (∀ H' I' J', cycle H' I' J' →
        (valid H' ↔ ∃ v, Aligned Q e v ∧ passes (scale v H')) ∧
        (valid H' ↔ ∃ u, Aligned Q e u ∧ read (scale u H') (scale u I') (scale u J')) ∧
        (read H' I' J' ↔ valid H' ∧ ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e) ∧
        (valid H' → ∃ j v, Aligned Q e j ∧ ¬ SameRow Q j o ∧ Aligned Q e v ∧ ¬ SameRow Q v o ∧
          am_mul Q e o v j e ∧ (∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j) ∧
          (∀ b, Aligned Q e b → (CyclicMean Q e o t x y z (scale b H') e ↔ SameRow Q b v)) ∧
          passes (scale v H') ∧
          ∃ s u, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
            Aligned Q e u ∧ ¬ SameRow Q u o ∧ am_mul Q e o s v u ∧ am_mul Q e o u j s ∧
            TableAction K (maps u H') ∧ TableAction L (maps u H') ∧
            Equivalent (maps u H') (maps s (scale v H')) ∧
            am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s (scale v H') ∧
            ∀ q, Aligned Q e q → ¬ SameRow Q q o →
            (returns q H' I' J' ↔ SameRow Q q u) ∧
            (returns q I' J' H' ↔ SameRow Q q u) ∧
            (returns q J' H' I' ↔ SameRow Q q u))) ∧
      (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔ passes (scale Z H'))) ∧
      (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
        ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
        am_mul Q e o j Z e ∧ am_star Q e o i k ∧
        (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) ∧
      (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
        ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
          ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
            Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        read I' J' H' ∧ read J' H' I' ∧
        TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
        TableAction L (AreaOutput Q e o f J')) ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
          am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
          ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
          apart H' I' ∧ apart I' J' ∧ apart J' H') := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,apart,ex,all⟩ :=
    particle_rephase_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' aa bb mn mm nn prod me ne diff
  have means := particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz
  have mixed := particle_cyclic_mixed w two three neg mn row left right means.1
  have unique := particle_cyclic_unique w kc two three neg mn mm nn prod td row left right
  have bx := particle_line_unit_product w kc two three pb.1 fg hf.2.2 hg.2.2
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  have area : ∀ x y u v i, R' x u → R' y v → wa Q e f o x y i → wa Q e f o u v i :=
    fun _ _ _ _ _ => particle_closure_area w first second fr gr ph.2.2
  have nm : ¬ SameRow Q m o := fun mo => am_one_live w ((am_zero w prod).mpr (.inl mo))
  obtain ⟨T',exchange⟩ := ex
  obtain ⟨_,_,_,ep,graphs,unequal,_,old⟩ := all T' exchange
  obtain ⟨W',i,k',hit,ei,fk,different,_⟩ := unequal
  have rz : Aligned Q e Z := by
    obtain ⟨_,star,_⟩ := norm
    exact am_star_axis w star
  have nz : ¬ SameRow Q Z o := fun zo => am_one_live w
    ((am_zero w td).mpr (.inl ((norm_zero w norm).mpr zo)))
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,apart,?_⟩
  intro scale cycle passes maps weights returns valid read separate
  have cycles : ∀ H', PowerSpace Q e o K r H' → ∃ I' J', cycle H' I' J' := by
    intro H' ph'
    obtain ⟨I',pi,move⟩ := particle_space_pull (particle_power_space w kc lp r) test.1 cl ph'
    have ih : SectionMove R' I' H' := fun {_ _} uv s => move _ _ s uv
    obtain ⟨j,rj,unit⟩ := means.1 H' ph'
    obtain ⟨_,tj,_⟩ := am_total w rt j
    obtain ⟨J',pj,ji,hj,_⟩ := particle_tripod_sum w kc lp two three neg test.1 dual.1 cl back xy xz
      unique pb bx ((test.2.1 xy e).mp bx) ((dual.2.1 xz e).mp bx) ph' pi
      ((unit j).mpr am_refl) tj (am_closed w tj rj) ih
    exact ⟨I',J',ph',pi,pj,ih,ji,hj⟩
  have adjust := particle_mean_normalize w kc lp two three neg mn first second test.1 ph.2.2 fr gr aa bb
    mixed means.1 means.2.2.2.1
  have turn := particle_mean_turn w kc lp two three old
  have compare := particle_mean_compare w kc lp two three means.1 means.2.2.2.1 adjust turn
  have fixed := particle_mean_exact w kc lp two three rz means.2.2.2.1 compare
  have law' := particle_mean_equation w kc lp ph phaseGap norm rz nz means.1 means.2.2.2.1 ep fixed
  exact ⟨cycles,particle_mean_witness w kc lp cycles old ⟨W',i,k',hit,ei,fk,different⟩,
    compare,fixed,law',particle_mean_graph w kc two three norm rz nz test.1 mixed cycles graphs fixed law',
    particle_mean_rotate w kc lp two three test.1 dual.1 inv area compare,
    particle_mean_six w kc two three first second test.1 ph.2.2 fr gr aa bb nm me
      (fun H' ph' => (low H' ph').2) (fun H' ph' => (high H' ph').2) law'⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMeanReturn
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

/-- At every admitted unit, test the area maps without fixing
    a scale, mean, exchange, or endpoint. Exact composition and
    preservation give the equation and the six distinct readings. -/
theorem particle_mean_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ f r t k g h l p d, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t l g ∧ am_mul Q e o t p r ∧ IntrinsicSum Q e l p ∧
      am_mul Q e o t d e ∧ IntrinsicSum Q d l o ∧ IntrinsicSum Q d p e ∧
      ¬ SameRow Q p l ∧ (∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a l ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b l) ∧
      PlaneFrame Q e o e e f ∧
      SharedAtom Q e o K L (PowerSpace Q e o K e) ∧ SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        ∃ Z, IntrinsicSum Q b Z a ∧ NormAt Q e o Z t ∧
          (∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L Z I F R) ∧
        ∃ m n, am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
        ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
        am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) ∧
        ∃ x y z F' G' A' B' R' S',
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
          (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
          (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
          PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
          SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
          (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
          R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
          MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
          MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
          BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
          (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
            (∀ Φ, ProductReading Q e o K L Φ →
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
              (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
              (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
          (∀ H', PowerSpace Q e o K r H' →
            (Coupling Q e o t K (OuterReading Q e o F' H') ∧
              ∀ y, AxisWeight Q e o K L o (fun x z => OuterReading Q e o F' H' x y z)) ∧
            Equivalent (OuterReading Q e o F' H' x) H') ∧
          (∀ H', PowerSpace Q e o K r H' →
            (Coupling Q e o t K (OuterReading Q e o G' H') ∧
              ∀ y, AxisWeight Q e o K L e (fun x z => OuterReading Q e o G' H' x y z)) ∧
            Equivalent (OuterReading Q e o G' H' x) H') ∧
          (∀ H' I' d, PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
            ColumnPair Q e o K r H' H' d → ¬ SameRow Q d o →
            (¬ ∀ a, Equivalent (OuterReading Q e o F' H' a) (OuterReading Q e o G' I' a)) ∧
            (ColumnPair Q e o K r I' H' o →
              (¬ ∀ a, Equivalent (OuterReading Q e o F' H' a) (OuterReading Q e o F' I' a)) ∧
              (¬ ∀ a, Equivalent (OuterReading Q e o G' H' a) (OuterReading Q e o G' I' a)))) ∧
          let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
          let cycle := fun (H' I' J' : X → X → Prop) =>
            PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
            SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
          let passes := fun H' : X → X → Prop =>
            PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
            ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
              ∃ D', PowerSpace Q e o K r D' ∧
              ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                AreaOutput Q e o f D' x p) ∧
            (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
              TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
          let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
          let mix := fun (s : X) (H' : X → X → Prop) =>
            (∀ u v, maps s H' e u → maps s H' f v →
              F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
                am_star Q e o s k ∧ am_mul Q e o k k l ∧
                NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
            (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
            (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
          let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
            ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
              AreaOutput Q e o f (SectionScale Q e o d J') x p
          let valid := fun H' : X → X → Prop =>
            PowerSpace Q e o K r H' ∧ (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
              ∃ D', PowerSpace Q e o K r D' ∧
              ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                AreaOutput Q e o f D' x p) ∧
            (∃ s, Aligned Q e s ∧
              TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))
          let read := fun (H' I' J' : X → X → Prop) =>
            TableAction K (AreaOutput Q e o f H') ∧
            ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
          let apart := fun (H' I' : X → X → Prop) =>
            (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
            (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
            (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
          (∀ H', PowerSpace Q e o K r H' → ∃ I' J', cycle H' I' J') ∧
          (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
            ¬ SameRow Q i k) ∧
          (∀ H' I' J', cycle H' I' J' →
            (valid H' ↔ ∃ v, Aligned Q e v ∧ passes (scale v H')) ∧
            (valid H' ↔ ∃ u, Aligned Q e u ∧ read (scale u H') (scale u I') (scale u J')) ∧
            (read H' I' J' ↔ valid H' ∧ ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e) ∧
            (valid H' → ∃ j v, Aligned Q e j ∧ ¬ SameRow Q j o ∧ Aligned Q e v ∧ ¬ SameRow Q v o ∧
              am_mul Q e o v j e ∧ (∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j) ∧
              (∀ b, Aligned Q e b → (CyclicMean Q e o t x y z (scale b H') e ↔ SameRow Q b v)) ∧
              passes (scale v H') ∧
              ∃ s u, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
                Aligned Q e u ∧ ¬ SameRow Q u o ∧ am_mul Q e o s v u ∧ am_mul Q e o u j s ∧
                TableAction K (maps u H') ∧ TableAction L (maps u H') ∧
                Equivalent (maps u H') (maps s (scale v H')) ∧
                am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s (scale v H') ∧
                ∀ q, Aligned Q e q → ¬ SameRow Q q o →
                (returns q H' I' J' ↔ SameRow Q q u) ∧
                (returns q I' J' H' ↔ SameRow Q q u) ∧
                (returns q J' H' I' ↔ SameRow Q q u))) ∧
          (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔ passes (scale Z H'))) ∧
          (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
            ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
            am_mul Q e o j Z e ∧ am_star Q e o i k ∧
            (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) ∧
          (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
            ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
              ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
                Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            read I' J' H' ∧ read J' H' I' ∧
            TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
            TableAction L (AreaOutput Q e o f J')) ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
              am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
              ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
              apart H' I' ∧ apart I' J' ∧ apart J' H')
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  obtain ⟨d,p,l,td,tp,tl,dp,dl,diff,gap,sum,_⟩ := particle_third_balance w two three neg
  have rl := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dl
  obtain ⟨_,lin,quad,_⟩ := particle_four_atoms w kc lp two three four
  refine ⟨f,r,t,k,g,h,l,p,d,two,three,four,neg,opp,tl,tp,gap,td,dl,dp,diff,sum,
    particle_composition_obstruction w two diff,particle_primitive_basis w,lin,quad,
    sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  obtain ⟨m,bm,aa,_⟩ := particle_trace_phase w ph neg
  obtain ⟨n,an,bb,_⟩ := particle_trace_phase w (sixth_reverse w ph) neg
  obtain ⟨me,ne,dist,mm,nn,mn,roots⟩ := particle_center_roots w ph aa bb
  obtain ⟨s,ms⟩ := add m n
  have mg := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w bm an (sixth_reverse w ph).2.1 ms) neg)).mp ms
  exact ⟨ca,cb,z,bz,norm,graph,m,n,aa,bb,me,ne,dist,mm,nn,mn,roots,
    particle_mean_frame w kc lp two three four neg opp ph bz norm tp tl rl gap roots td dp dl aa bb mg mm nn mn me ne dist⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSharedGain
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

/-- The first input at unit reading fixes the gain on every other
    first input. The same gain multiplies the entire second graph. -/
theorem particle_shared_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K e F') (pu : PowerSpace Q e o K e U')
    (ph : PowerSpace Q e o K r H') (pc : PowerSpace Q e o K r C')
    (tx : T' x u) (te : T' e v) (fx : F' x e) (us : U' u s)
    (ei : H' e i) (ni : ¬ SameRow Q i o) :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    carries T' F' H' U' C' →
      SectionMove T' H' (SectionScale Q e o s C') ∧
      ∀ x y a b, T' x y → F' x a → U' y b → am_mul Q e o s a b := by
  intro carries move
  have slice : SectionMove T' H' (SectionScale Q e o s C') := by
    intro p q pq j
    constructor
    · intro hp
      obtain ⟨a,b,ua,cb,ab⟩ := (move x u p q tx pq j).mp ⟨e,j,fx,hp,am_one_left⟩
      exact ⟨b,cb,am_move w ab (particle_section_single w kc two three pu.1 ua us) am_refl am_refl⟩
    rintro ⟨b,cb,sb⟩
    obtain ⟨a,d,fa,hd,ad⟩ := (move x u p q tx pq j).mpr ⟨s,b,us,cb,sb⟩
    have ae := particle_section_single w kc two three pf.1 fa fx
    exact particle_section_rows w kc ph.1 hd (am_congr w am_one_left ad (am_rev ae) am_refl)
  obtain ⟨c,vc,sc⟩ := (slice te i).mp ei
  have nc : ¬ SameRow Q c o := fun co => ni ((am_zero w sc).mpr (.inr co))
  refine ⟨slice,?_⟩
  intro p q a b pq fa ub
  have ra := particle_section_aligned w kc pf.1 fa
  obtain ⟨z,ai,_⟩ := am_total w ra i
  obtain ⟨l,m,ul,vm,lm⟩ := (move p q e v pq te z).mp ⟨a,i,fa,ei,ai⟩
  have bc := am_move w lm (particle_section_single w kc two three pu.1 ul ub)
    (particle_section_single w kc two three pc.1 vm vc) am_refl
  obtain ⟨_,sa,_⟩ := am_total w (ad_axis w sc) a
  have dc := am_compose w (aq_comm w sa ra) sc ai
  exact am_move w sa am_refl am_refl (particle_action_cancel w nc dc bc)


/-- An equality between two scaled graphs with the same live mean
    also equates their scales. -/
theorem particle_shared_balance (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (means : ∀ H', PowerSpace Q e o K r H' → ∃ j, Aligned Q e j ∧
      ∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b)
    (pc : PowerSpace Q e o K r C') (ra : Aligned Q e a) (rb : Aligned Q e b)
    (cj : CyclicMean Q e o t x y z C' j) (dk : CyclicMean Q e o t x y z D' k)
    (jz : am_mul Q e o j Z e) (kz : am_mul Q e o k Z e)
    (sub : ∀ p q, SectionScale Q e o b D' p q → SectionScale Q e o a C' p q) :
    SameRow Q a b := by
  have nz : ¬ SameRow Q Z o := fun zo => am_one_live w ((am_zero w jz).mpr (.inr zo))
  have nj : ¬ SameRow Q j o := fun jo => am_one_live w ((am_zero w jz).mpr (.inl jo))
  have kj := particle_action_cancel w nz kz jz
  obtain ⟨u,aj,_⟩ := am_total w ra j
  obtain ⟨v,bk,_⟩ := am_total w rb k
  obtain ⟨i,l,m,p,q,xi,yl,zm,lm,ip,tv⟩ := times _ _ _ _ dk bk
  have cv : CyclicMean Q e o t x y z (SectionScale Q e o a C') v :=
    ⟨i,l,m,p,q,sub _ _ xi,sub _ _ yl,sub _ _ zm,lm,ip,tv⟩
  obtain ⟨_,_,row⟩ := means _ ((particle_power_space w kc lp r).2.1.1 a _ ra pc)
  have vu := am_trans ((row v).mp cv) (am_rev ((row u).mp (times _ _ _ _ cj aj)))
  exact particle_action_cancel w nj aj (am_move w bk am_refl kj vu)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSharedScalar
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

/-- Equal gains on the two recovered coordinates determine the action
    on every point, with no assumed value for its norm. -/
theorem particle_shared_scalar (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kt : TableAction K T') (rs : Aligned Q e s)
    (ft : MotionGain Q e o T' F' s) (gt : MotionGain Q e o T' G' s) :
    Equivalent T' (am_mul Q e o s) := by
  have forward : ∀ x y, T' x y → am_mul Q e o s x y := by
    intro x y xy
    obtain ⟨u,sx,_⟩ := am_total w rs x
    obtain ⟨a,xa,_⟩ := ap_total w x e
    obtain ⟨b,xb,_⟩ := ap_total w x f
    obtain ⟨c,yc,_⟩ := ap_total w y e
    obtain ⟨d,yd,_⟩ := ap_total w y f
    have sa := ft x y a c xy ((first x a).mpr xa) ((first y c).mpr yc)
    have sb := gt x y b d xy ((second x b).mpr xb) ((second y d).mpr yd)
    have uy := frame_separates w (particle_primitive_basis w)
      (ap_linear w xa sx sa) yc (ap_linear w xb sx sb) yd
    exact am_move w sx am_refl am_refl uy
  intro x y
  refine ⟨forward x y,?_⟩
  intro sy
  obtain ⟨u,xu⟩ := kt.total x
  have uy := am_congr w (forward x u xu) sy am_refl am_refl
  exact kt.respects am_refl ((hs_point_rows w kc lp u y).2.mp uy) xu


/-- A common gain enters once on the first input and twice on the
    second. The common nonzero mean measures their product exactly. -/
theorem particle_shared_cube (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (means : ∀ H', PowerSpace Q e o K r H' → ∃ j, Aligned Q e j ∧
      ∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b)
    (kt : TableAction K T') (rs : Aligned Q e s)
    (eq : Equivalent T' (am_mul Q e o s))
    (ph : PowerSpace Q e o K r H') (pc : PowerSpace Q e o K r C')
    (hj : CyclicMean Q e o t x y z H' j) (ck : CyclicMean Q e o t x y z C' k)
    (jz : am_mul Q e o j Z e) (kz : am_mul Q e o k Z e)
    (mv : SectionMove T' H' (SectionScale Q e o s C')) :
    hs_cube Q e o s e ∧ Equivalent H' C' := by
  obtain ⟨l,ss,_⟩ := am_total w rs s
  obtain ⟨d,sl,_⟩ := am_total w rs l
  have rd := am_closed w sl (am_closed w ss rs)
  have pow := (rpow_step w (rpow_one w rs) two).mpr ss
  have sub : ∀ p q, SectionScale Q e o d C' p q → SectionScale Q e o e H' p q := by
    rintro p q ⟨u,cu,du⟩
    obtain ⟨v,pv⟩ := kt.total p
    obtain ⟨c,lu,vc⟩ := particle_power_gain w pc.2 pow _ _ _ ((eq p v).mp pv) cu
    obtain ⟨_,sc,_⟩ := am_total w rs c
    have sq := am_move w sc am_refl am_refl (am_congr w (am_compose w sl lu sc) du am_refl am_refl)
    exact ⟨q,(mv pv q).mpr ⟨c,vc,sq⟩,am_one_left⟩
  have ed := particle_shared_balance w kc lp means times ph am_unit rd hj ck jz kz sub
  have same : ∀ p q, C' p q → H' p q := fun p q cq =>
    (particle_mean_identity w kc ph p q).mp (sub p q ⟨q,cq,am_move w am_one_left ed am_refl am_refl⟩)
  refine ⟨⟨l,ss,am_move w sl am_refl am_refl (am_rev ed)⟩,?_⟩
  intro p q
  refine ⟨?_,same p q⟩
  intro hq
  obtain ⟨u,cu⟩ := (particle_span w kc two three pc.1 p).1
  exact particle_section_rows w kc pc.1 cu
    (particle_section_single w kc two three ph.1 (same p u cu) hq)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSharedDirect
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

/-- Allow the two targets to be different. Surjectivity exposes the
    two scaled targets on the whole plane before the mean is compared. -/
theorem particle_shared_direct (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (fx : F' x e) (gx : G' x e)
    (means : ∀ H', PowerSpace Q e o K r H' → ∃ j, Aligned Q e j ∧
      ∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b)
    (low : ∀ H', PowerSpace Q e o K r H' → Coupling Q e o t K (OuterReading Q e o F' H'))
    (high : ∀ H', PowerSpace Q e o K r H' → Coupling Q e o t K (OuterReading Q e o G' H')) (Z : X) :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let fixed := fun (T' : X → X → Prop) => ∃ s, hs_cube Q e o s e ∧ Equivalent T' (am_mul Q e o s)
    let live := fun (H' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ (∃ i, H' e i ∧ ¬ SameRow Q i o) ∧
      ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e
    (∀ T' H' C' D', TableAction K T' → live H' → live C' → live D' →
      (carries T' F' H' F' C' ∧ carries T' G' H' G' D' ↔
        fixed T' ∧ Equivalent H' C' ∧ Equivalent H' D')) := by
  intro carries fixed live T' H' C' D' kt h c d
  obtain ⟨ph,⟨i,ei,ni⟩,j,hj,jz⟩ := h
  obtain ⟨pc,_,l,cl,lz⟩ := c
  obtain ⟨pd,_,k,dk,kz⟩ := d
  constructor
  · rintro ⟨left,right⟩
    obtain ⟨u,tx⟩ := kt.total x
    obtain ⟨v,te⟩ := kt.total e
    obtain ⟨s,us⟩ := (particle_span w kc two three pf.1 u).1
    obtain ⟨b,ub⟩ := (particle_span w kc two three pg.1 u).1
    have rs := particle_section_aligned w kc pf.1 us
    have rb := particle_section_aligned w kc pg.1 ub
    obtain ⟨hc,ft⟩ := particle_shared_gain w kc two three pf pf ph pc tx te fx us ei ni left
    obtain ⟨hd,_⟩ := particle_shared_gain w kc two three pg pg ph pd tx te gx ub ei ni right
    have sb : SameRow Q s b := by
      refine particle_shared_balance w kc lp means times pc rs rb cl dk lz kz ?_
      intro p q dq
      obtain ⟨y,yp⟩ := kt.onto p
      exact (hc yp q).mp ((hd yp q).mpr dq)
    obtain ⟨hd',gt⟩ := particle_shared_gain w kc two three pg pg ph pd tx te gx
      (particle_section_rows w kc pg.1 ub (am_rev sb)) ei ni right
    have scalar := particle_shared_scalar w kc lp first second kt rs ft gt
    obtain ⟨cube,ec⟩ := particle_shared_cube w kc lp two three means times kt rs scalar ph pc hj cl jz lz hc
    exact ⟨⟨s,cube,scalar⟩,ec,
      (particle_shared_cube w kc lp two three means times kt rs scalar ph pd hj dk jz kz hd').2⟩
  rintro ⟨⟨s,cube,eq⟩,ec,ed⟩
  have central := particle_center_suffices w kc lp two three cube eq
  have keep : ∀ U' V', Coupling Q e o t K (OuterReading Q e o U' H') →
      Equivalent H' V' → carries T' U' H' U' V' := by
    intro U' V' joint same p u q v pu qv a
    refine (joint.2.2 T' kt central.2.2 p q u v pu qv a).trans ?_
    constructor
    · rintro ⟨l,m,ul,vm,prod⟩
      exact ⟨l,m,ul,(same v m).mp vm,prod⟩
    rintro ⟨l,m,ul,vm,prod⟩
    exact ⟨l,m,ul,(same v m).mpr vm,prod⟩
  exact ⟨keep _ _ (low _ ph) ec,keep _ _ (high _ ph) ed⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSharedFlip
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

/-- Fit the coefficients using the two measured endpoints and mean. -/
theorem particle_shared_fit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ph : PowerSpace Q e o K r H') (ei : H' e i) (fk : H' f k)
    (hj : CyclicMean Q e o t x y z H' j) :
    PlaneFit Q e o H' (BlockTwo Q e o f) i j k o := by
  obtain ⟨a,b,c,ra,rb,rc,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  obtain ⟨ea,fc⟩ := particle_tripod_ends w kc ph fit
  have ai := particle_section_single w kc two three ph.1 ea ei
  have ck := particle_section_single w kc two three ph.1 fc fk
  have jb := (mixed H' a b c ph ra rb rc fit j).mp hj
  intro u A B C D block
  obtain ⟨v,uv,blend⟩ := fit u A B C D block
  exact ⟨v,uv,particle_blend_move w blend ⟨ai,am_rev jb,ck,am_refl⟩⟩


/-- The mixed coefficient stays fixed under exchange. Both endpoints
    exchange places on the full graph, including zero readings. -/
theorem particle_shared_flip (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (swap : ∀ x y, W' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (ph : PowerSpace Q e o K r H') (pc : PowerSpace Q e o K r C')
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (other : PlaneFit Q e o C' (BlockTwo Q e o f) k j i o) :
    SectionMove W' H' C' := by
  intro u v uv z
  obtain ⟨a,b,l,m,n,ua,ub,aa,ab,bb,block⟩ := particle_tripod_point w u
  have vb := (first v b).mp ((swap u v uv b).2.mp ((second u b).mpr ub))
  have va := (second v a).mp ((swap u v uv a).1.mp ((first u a).mpr ua))
  have flipped := particle_tripod_block w vb va bb (aq_comm w ab ub.1) aa
  obtain ⟨p,up,A,B,C,D,R,S,li,mj,nk,zero,ac,bd,rs⟩ := fit u l m n o block
  obtain ⟨q,vq,blend⟩ := other v n m l o flipped
  have pq := particle_blend_same w
    ⟨C,B,A,D,R,S,nk,mj,li,zero,an_swap w ac,bd,rs⟩ blend
  exact ⟨fun uz => particle_section_rows w kc pc.1 vq
      (am_trans (am_rev pq) (particle_section_single w kc two three ph.1 up uz)),
    fun vz => particle_section_rows w kc ph.1 up
      (am_trans pq (particle_section_single w kc two three pc.1 vq vz))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSharedMirror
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

/-- Every exact graph has an exact exchanged graph, determined by
    conjugating its endpoint. The size equation is preserved. -/
theorem particle_shared_mirror (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (fe : W' f e)
    (swap : ∀ x y, W' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)) (Z : X) (R' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    let live := fun (H' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ (∃ i, H' e i ∧ ¬ SameRow Q i o) ∧
      ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e
    let mirror := fun (H' C' : X → X → Prop) =>
      ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
      ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
        ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
          Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') →
    (∀ H', exactGraph H' → live H' ∧ (∃ U', exactGraph U' ∧ SectionMove W' H' U') ∧
      ∀ C', exactGraph C' → (SectionMove W' H' C' ↔ mirror H' C')) := by
  intro cycle read exactGraph live mirror equation image H' valid
  obtain ⟨I',J',orbit,hit⟩ := valid
  obtain ⟨i,j,k,ei,fk,hj,jz,ik,n,h,⟨l,il,prod⟩,tn,rh⟩ := (equation H' I' J' orbit).mp hit
  have lk := am_star_congr w il ik am_refl
  have ki := am_star_rev w ik
  have rk := am_star_axis w ki
  have ni : ¬ SameRow Q i o := by
    intro io
    have no := (am_zero w prod).mpr (.inl io)
    exact am_one_live w ((am_zero w rh).mpr (.inr ((am_zero w tn).mpr (.inr no))))
  have nz : ¬ SameRow Q Z o := fun zo => am_one_live w ((am_zero w jz).mpr (.inr zo))
  have fit := particle_shared_fit w kc two three mixed orbit.1 ei fk hj
  have test : ∀ C', exactGraph C' → (SectionMove W' H' C' ↔ mirror H' C') := by
    rintro C' ⟨A',B',other,good⟩
    constructor
    · intro move
      exact ⟨i,k,ei,(move fe k).mp fk,ik⟩
    rintro ⟨u,v,eu,ev,uv⟩
    obtain ⟨a,b,c,ea,fc,cb,bz,ac,_⟩ := (equation C' A' B' other).mp good
    have ui := particle_section_single w kc two three orbit.1.1 eu ei
    have vk := am_star_congr w uv ik ui
    have ak := am_trans (particle_section_single w kc two three other.1.1 ea ev) vk
    have ci := am_star_congr w ac ki ak
    have bj := particle_action_cancel w nz bz jz
    have raw := particle_shared_fit w kc two three mixed other.1 ea fc cb
    have flip : PlaneFit Q e o C' (BlockTwo Q e o f) k j i o := by
      intro p A B C D block
      obtain ⟨q,pq,blend⟩ := raw p A B C D block
      exact ⟨q,pq,particle_blend_move w blend ⟨ak,bj,ci,am_refl⟩⟩
    intro p q pq
    exact particle_shared_flip w kc two three first second swap orbit.1 other.1 fit flip pq
  have kn : NormAt Q e o k n := ⟨i,ki,aq_comm w (am_move w prod am_refl lk am_refl) rk⟩
  obtain ⟨U',V',D',other,good,ek,_⟩ := (image k).mp ⟨n,h,kn,tn,rh⟩
  have liveU : exactGraph U' := ⟨V',D',other,good⟩
  exact ⟨⟨orbit.1,⟨i,ei,ni⟩,j,hj,jz⟩,⟨U',liveU,(test _ liveU).mpr ⟨i,k,ei,ek,ik⟩⟩,test⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSharedExchange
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

/-- Move the source by the exchange first, then use the same test
    on the remaining motion. Both implications are pointwise. -/
theorem particle_shared_exchange
    (kw : TableAction K W') (fa : SectionMove W' F' A') (hu : SectionMove W' H' U') :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    carries T' F' H' G' C' ↔ carries (Chain (Reverse W') T') A' U' G' C' := by
  intro carries
  have change : ∀ x u y v, W' x u → W' y v → ∀ z,
      OuterReading Q e o F' H' x y z ↔ OuterReading Q e o A' U' u v z := by
    intro x u y v xu yv z
    constructor
    · rintro ⟨a,b,xa,yb,ab⟩
      exact ⟨a,b,(fa xu a).mp xa,(hu yv b).mp yb,ab⟩
    rintro ⟨a,b,ua,vb,ab⟩
    exact ⟨a,b,(fa xu a).mpr ua,(hu yv b).mpr vb,ab⟩
  constructor
  · rintro move p u q v ⟨x,xp,xu⟩ ⟨y,yq,yv⟩ z
    exact (change x p y q xp yq z).symm.trans (move x u y v xu yv z)
  intro move x u y v xu yv z
  obtain ⟨p,xp⟩ := kw.total x
  obtain ⟨q,yq⟩ := kw.total y
  exact (change x p y q xp yq z).trans (move p u q v ⟨x,xp,xu⟩ ⟨y,yq,yv⟩ z)


/-- Joint classification in either order. No agreement between the
    two target quadratics or prior action on the labels is required. -/
theorem particle_shared_pair (kw : TableAction K W')
    (swap : ∀ x y, W' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (Q : X → X → Prop) (e o f r t x y z Z : X) (R' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    let live := fun (H' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ (∃ i, H' e i ∧ ¬ SameRow Q i o) ∧
      ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e
    let mirror := fun (H' C' : X → X → Prop) =>
      ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let fixed := fun (T' : X → X → Prop) => ∃ s, hs_cube Q e o s e ∧ Equivalent T' (am_mul Q e o s)
    (∀ H', exactGraph H' → live H' ∧ (∃ U', exactGraph U' ∧ SectionMove W' H' U') ∧
      ∀ C', exactGraph C' → (SectionMove W' H' C' ↔ mirror H' C')) →
    (∀ T' H' C' D', TableAction K T' → live H' → live C' → live D' →
      (carries T' F' H' F' C' ∧ carries T' G' H' G' D' ↔
        fixed T' ∧ Equivalent H' C' ∧ Equivalent H' D')) →
    (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
      (carries T' F' H' F' C' ∧ carries T' G' H' G' D' ↔
        fixed T' ∧ Equivalent H' C' ∧ Equivalent H' D')) ∧
    (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
      (carries T' F' H' G' C' ∧ carries T' G' H' F' D' ↔
        fixed (Chain (Reverse W') T') ∧ mirror H' C' ∧ mirror H' D')) := by
  intro cycle read exactGraph live mirror carries fixed reflect direct
  refine ⟨fun T' H' C' D' kt h c d =>
    direct T' H' C' D' kt (reflect H' h).1 (reflect C' c).1 (reflect D' d).1,?_⟩
  intro T' H' C' D' kt h c d
  obtain ⟨_,⟨U',u,hu⟩,test⟩ := reflect H' h
  have fg : SectionMove W' F' G' := fun {_ _} xy a => (swap _ _ xy a).1
  have gf : SectionMove W' G' F' := fun {_ _} xy a => (swap _ _ xy a).2
  have left := particle_shared_exchange (Q:=Q) (e:=e) (o:=o) (T':=T') (G':=G') (C':=C') kw fg hu
  have right := particle_shared_exchange (Q:=Q) (e:=e) (o:=o) (T':=T') (G':=F') (C':=D') kw gf hu
  have step := direct _ U' D' C' (action_chain (hs_action_reverse kw) kt)
    (reflect U' u).1 (reflect D' d).1 (reflect C' c).1
  have both : ∀ V', exactGraph V' → (Equivalent U' V' ↔ mirror H' V') := by
    intro V' hv
    refine Iff.trans ?_ (test V' hv)
    constructor
    · intro eq p q pq a
      exact (hu pq a).trans (eq q a)
    intro mv q a
    obtain ⟨p,pq⟩ := kw.onto q
    exact (hu pq a).symm.trans (mv pq a)
  constructor
  · rintro ⟨l,r⟩
    obtain ⟨sc,ud,uc⟩ := step.mp ⟨right.mp r,left.mp l⟩
    exact ⟨sc,(both _ c).mp uc,(both _ d).mp ud⟩
  rintro ⟨sc,hc,hd⟩
  obtain ⟨r,l⟩ := step.mpr ⟨sc,(both _ d).mpr hd,(both _ c).mpr hc⟩
  exact ⟨left.mpr l,right.mpr r⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSharedActions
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

/-- Every root realizes both kinds of motion on both kernel faces. -/
theorem particle_shared_actions (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kw : TableAction K W') (lw : TableAction L W') :
    (∀ s, hs_cube Q e o s e →
      TableAction K (am_mul Q e o s) ∧ TableAction L (am_mul Q e o s) ∧
      TableAction K (Chain W' (am_mul Q e o s)) ∧ TableAction L (Chain W' (am_mul Q e o s)) ∧
      Equivalent (Chain (Reverse W') (Chain W' (am_mul Q e o s))) (am_mul Q e o s)) := by
  intro s cube
  have self : Equivalent (am_mul Q e o s) (am_mul Q e o s) := fun _ _ => Iff.rfl
  obtain ⟨ck,cl,_⟩ := particle_center_suffices w kc lp two three cube self
  refine ⟨ck.1,cl.1,action_chain kw ck.1,action_chain lw cl.1,?_⟩
  intro x y
  constructor
  · rintro ⟨u,ux,v,uv,vy⟩
    exact am_move w vy am_refl ((hs_action_linear w kc lp kw).2.1 uv ux) am_refl
  intro xy
  obtain ⟨u,ux⟩ := kw.onto x
  exact ⟨u,ux,x,ux,xy⟩


/-- The labels cannot collapse to one label, even when the source and
    target quadratics are unrelated. Compare at the unit and take
    a preimage of a nonzero target reading. -/
theorem particle_shared_clash (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kt : TableAction K T') (pu : PowerSpace Q e o K e U')
    (pi : PowerSpace Q e o K r I') (pd : PowerSpace Q e o K r D')
    (ei : H' e i) (ni : ¬ SameRow Q i o) (ej : D' e j) (nj : ¬ SameRow Q j o) :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    ¬ (carries T' F' H' U' C' ∧ carries T' G' I' U' D') := by
  intro carries both
  obtain ⟨p,ep⟩ := kt.total e
  have basis := particle_primitive_basis w
  obtain ⟨a,b,ua,_,ab⟩ := (both.1 e p e p ep ep i).mp
    ⟨e,i,(first e e).mpr basis.2.1,ei,am_one_left⟩
  obtain ⟨y,ye⟩ := kt.onto e
  obtain ⟨l,yl⟩ := (particle_span w kc two three pi.1 y).1
  obtain ⟨c,d,uc,ed,cd⟩ := (both.2 e p y e ep ye o).mp
    ⟨o,l,(second e o).mpr basis.2.2.2,yl,am_zero_left⟩
  have ca := particle_section_single w kc two three pu.1 uc ua
  have dj := particle_section_single w kc two three pd.1 ed ej
  rcases (am_zero w (am_move w cd ca dj am_refl)).mp am_refl with ao|jo
  · exact ni ((am_zero w ab).mpr (.inl ao))
  exact nj jo

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSharedCube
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

/-- For nonzero input, equality of cubes detects precisely those
    changes of scalar whose own cube returns the unit. -/
theorem particle_shared_ratio (w : rw_marked Q e o f M D₀ P)
    (ri : Aligned Q e i) (ni : ¬ SameRow Q i o) (si : am_mul Q e o s i k) :
    (∃ q, hs_cube Q e o i q ∧ hs_cube Q e o k q) ↔ hs_cube Q e o s e := by
  have rs := ad_axis w si
  constructor
  · rintro ⟨q,iq,l,kk,kl⟩
    obtain ⟨u,ss,_⟩ := am_total w rs s
    obtain ⟨p,su,_⟩ := am_total w rs u
    obtain ⟨v,pq,_⟩ := am_total w (am_closed w su (am_closed w ss rs)) q
    obtain ⟨d,kk',kd⟩ := hs_cube_product w ⟨u,ss,su⟩ iq si pq
    have vq := am_congr w kd kl am_refl (am_congr w kk' kk am_refl am_refl)
    have nq : ¬ SameRow Q q o := fun qo => ni ((hs_cube_zero w iq).mp qo)
    have pe := particle_action_cancel w nq (am_move w pq am_refl am_refl vq) am_one_left
    exact ⟨u,ss,am_move w su am_refl am_refl pe⟩
  intro cube
  obtain ⟨l,ii,_⟩ := am_total w ri i
  obtain ⟨q,il,_⟩ := am_total w ri l
  have iq : hs_cube Q e o i q := ⟨l,ii,il⟩
  exact ⟨q,iq,hs_cube_product w cube iq si am_one_left⟩


/-- Test an arbitrary scalar against all three readings together. -/
theorem particle_shared_three (w : rw_marked Q e o f M D₀ P)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (mm : am_mul Q e o m m n)
    (mi : am_mul Q e o m i c) (mc : am_mul Q e o m c h)
    (ni : ¬ SameRow Q i o) (ri : Aligned Q e i) (rk : Aligned Q e k) :
    (∃ q, hs_cube Q e o i q ∧ hs_cube Q e o k q) ↔
      SameRow Q i k ∨ SameRow Q c k ∨ SameRow Q h k := by
  obtain ⟨s,si⟩ := ap_divide w ri rk ni
  have nh := am_compose w mm mi mc
  refine (particle_shared_ratio w ri ni si).trans ((roots s).trans ?_)
  constructor
  · rintro (se|sm|sn)
    · exact .inl (am_congr w am_one_left si (am_rev se) am_refl)
    · exact .inr (.inl (am_congr w mi si (am_rev sm) am_refl))
    exact .inr (.inr (am_congr w nh si (am_rev sn) am_refl))
  rintro (ik|ck|hk)
  · exact .inl (particle_action_cancel w ni si (am_move w am_one_left am_refl am_refl ik))
  · exact .inr (.inl (particle_action_cancel w ni si (am_move w mi am_refl am_refl ck)))
  exact .inr (.inr (particle_action_cancel w ni si (am_move w nh am_refl am_refl hk)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSharedOrbit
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

/-- The cube is a complete invariant of a cycle with no preferred
    starting graph. Its conjugate decides whether exchange stays inside. -/
theorem particle_shared_orbit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (mm : am_mul Q e o m m n) (R' F' G' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    let apart := fun (H' I' : X → X → Prop) =>
      (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
    let mirror := fun (H' C' : X → X → Prop) =>
      ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
    let sameCube := fun (H' C' : X → X → Prop) =>
      ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
    let closes := fun (H' : X → X → Prop) =>
      ∃ i k q, H' e i ∧ am_star Q e o i k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
      ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
        ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
          Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') →
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      read I' J' H' ∧ read J' H' I' ∧
      TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
      TableAction L (AreaOutput Q e o f J')) →
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
        am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
        ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
        apart H' I' ∧ apart I' J' ∧ apart J' H') →
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      (∀ C', exactGraph C' → (sameCube H' C' ↔
        Equivalent H' C' ∨ Equivalent I' C' ∨ Equivalent J' C')) ∧
      (closes H' ↔ mirror H' H' ∨ mirror H' I' ∨ mirror H' J')) := by
  intro cycle read exactGraph apart mirror sameCube closes equation image rotate six H' I' J' orbit hit
  obtain ⟨i,c,h,ei,ec,eh,mi,mc,_,ni,_⟩ := six H' I' J' orbit hit
  obtain ⟨goodI,goodJ,_⟩ := rotate H' I' J' orbit hit
  obtain ⟨ph,pi,pj,ih,ji,hj⟩ := orbit
  have orbit : cycle H' I' J' := ⟨ph,pi,pj,ih,ji,hj⟩
  have hH : exactGraph H' := ⟨I',J',orbit,hit⟩
  have hI : exactGraph I' := ⟨J',H',⟨pi,pj,ph,ji,hj,ih⟩,goodI⟩
  have hJ : exactGraph J' := ⟨H',I',⟨pj,ph,pi,hj,ih,ji⟩,goodJ⟩
  have single := fun {a b : X} (ea : H' e a) (eb : H' e b) =>
    particle_section_single w kc two three ph.1 ea eb
  have rows : ∀ u k, H' e u → Aligned Q e k →
      ((∃ q, hs_cube Q e o u q ∧ hs_cube Q e o k q) ↔
        SameRow Q i k ∨ SameRow Q c k ∨ SameRow Q h k) := by
    intro u k eu rk
    have ui := single eu ei
    have mu := am_move w mi am_refl (am_rev ui) am_refl
    have nu : ¬ SameRow Q u o := fun uo => ni (am_trans (am_rev ui) uo)
    refine (particle_shared_three w roots mm mu mc nu (particle_section_aligned w kc ph.1 eu) rk).trans ?_
    exact ⟨fun h => h.elim (fun uk => .inl (am_trans (am_rev ui) uk)) (fun a => .inr a),
      fun h => h.elim (fun ik => .inl (am_trans ui ik)) (fun a => .inr a)⟩
  have graphs : ∀ A' B' a b, exactGraph A' → exactGraph B' → A' e a → B' e b →
      (SameRow Q a b ↔ Equivalent A' B') := by
    rintro A' B' a b ⟨Z',D',ca,ga⟩ ⟨U',V',cb,gb⟩ ea eb
    constructor
    · intro ab
      have ba := particle_section_rows w kc cb.1.1 eb (am_rev ab)
      obtain ⟨u,_,_,eu,_,_,_,_,n,p,⟨v,uv,nv⟩,tn,rp⟩ := (equation _ _ _ ca).mp ga
      have ua := particle_section_single w kc two three ca.1.1 eu ea
      have size : ∃ n h, NormAt Q e o a n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e :=
        ⟨n,p,⟨v,am_star_move w uv ua am_refl,am_move w nv ua am_refl am_refl⟩,tn,rp⟩
      obtain ⟨_,_,_,_,_,_,unique⟩ := (image a).mp size
      have left := (unique _ _ _ ca ga ea).1
      have right := (unique _ _ _ cb gb ba).1
      exact fun x y => (left x y).symm.trans (right x y)
    intro eq
    exact particle_section_single w kc two three cb.1.1 ((eq e a).mp ea) eb
  constructor
  · intro C' good
    obtain ⟨A',B',cc,gc⟩ := good
    have hC : exactGraph C' := ⟨A',B',cc,gc⟩
    constructor
    · rintro ⟨u,k,q,eu,ek,uq,kq⟩
      rcases (rows u k eu (particle_section_aligned w kc cc.1.1 ek)).mp ⟨q,uq,kq⟩ with ik|ck|hk
      · exact .inl ((graphs _ _ _ _ hH hC ei ek).mp ik)
      · exact .inr (.inl ((graphs _ _ _ _ hI hC ec ek).mp ck))
      exact .inr (.inr ((graphs _ _ _ _ hJ hC eh ek).mp hk))
    intro same
    obtain ⟨k,ek⟩ := (particle_span w kc two three cc.1.1 e).1
    have alternatives : SameRow Q i k ∨ SameRow Q c k ∨ SameRow Q h k := by
      rcases same with a|a|a
      · exact .inl ((graphs _ _ _ _ hH hC ei ek).mpr a)
      · exact .inr (.inl ((graphs _ _ _ _ hI hC ec ek).mpr a))
      exact .inr (.inr ((graphs _ _ _ _ hJ hC eh ek).mpr a))
    obtain ⟨q,iq,kq⟩ := (rows i k ei (particle_section_aligned w kc cc.1.1 ek)).mpr alternatives
    exact ⟨i,k,q,ei,ek,iq,kq⟩
  constructor
  · rintro ⟨u,k,q,eu,uk,uq,kq⟩
    rcases (rows u k eu (am_star_axis w (am_star_rev w uk))).mp ⟨q,uq,kq⟩ with ik|ck|hk
    · exact .inl ⟨u,i,eu,ei,am_star_move w uk am_refl (am_rev ik)⟩
    · exact .inr (.inl ⟨u,c,eu,ec,am_star_move w uk am_refl (am_rev ck)⟩)
    exact .inr (.inr ⟨u,h,eu,eh,am_star_move w uk am_refl (am_rev hk)⟩)
  intro reflected
  have close : ∀ A' a, PowerSpace Q e o K r A' → A' e a →
      (SameRow Q i a ∨ SameRow Q c a ∨ SameRow Q h a) → mirror H' A' → closes H' := by
    rintro A' a pa ea alternatives ⟨u,b,eu,eb,ub⟩
    have ua := am_star_move w ub am_refl (particle_section_single w kc two three pa.1 eb ea)
    obtain ⟨q,uq,aq⟩ := (rows u a eu (am_star_axis w (am_star_rev w ua))).mpr alternatives
    exact ⟨u,a,q,eu,ua,uq,aq⟩
  rcases reflected with a|a|a
  · exact close H' i ph ei (.inl am_refl) a
  · exact close I' c pi ec (.inr (.inl am_refl)) a
  exact close J' h pj eh (.inr (.inr am_refl)) a

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSharedOrder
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

/-- Conjugating the endpoint exchanges the two nonidentity roots.
    Equality carries successors forward. Conjugacy reverses them. -/
theorem particle_shared_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kr : TableAction K R') (star : am_star Q e o m n) (mn : am_mul Q e o m n e)
    (F' G' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let apart := fun (H' I' : X → X → Prop) =>
      (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
    let mirror := fun (H' C' : X → X → Prop) =>
      ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
        am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
        ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
        apart H' I' ∧ apart I' J' ∧ apart J' H') →
    (∀ H' I' J' A' B' C', cycle H' I' J' → read H' I' J' →
      cycle A' B' C' → read A' B' C' →
      (Equivalent H' A' → Equivalent I' B' ∧ Equivalent J' C') ∧
      (mirror H' A' → mirror I' C' ∧ mirror J' B')) := by
  intro cycle read apart mirror six H' I' J' A' B' C' first hit second good
  constructor
  · intro same
    have ib := particle_mean_next kr first.2.2.2.1 second.2.2.2.1 same
    exact ⟨ib,particle_mean_next kr first.2.2.2.2.1 second.2.2.2.2.1 ib⟩
  rintro ⟨u,v,eu,ev,uv⟩
  obtain ⟨i,c,h,ei,ec,eh,mi,mc,_⟩ := six H' I' J' first hit
  obtain ⟨a,b,k,ea,eb,ek,_,mb,mk,_⟩ := six A' B' C' second good
  have ia := am_star_move w uv (particle_section_single w kc two three first.1.1 eu ei)
    (particle_section_single w kc two three second.1.1 ev ea)
  have nm := am_reverse w mn
  have na := particle_reassociate w nm mk am_one_left
  have nk := particle_reassociate w nm mb am_one_left
  have ck := ac_star_product w star ia mi na
  exact ⟨⟨c,k,ec,ek,ck⟩,⟨h,b,eh,eb,ac_star_product w star ck mc nk⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSharedSix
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

/-- Unordered membership in the six tables suffices. Each may
    land anywhere in the six. Neither a permutation nor a common
    target for the two readings is supplied. -/
theorem particle_shared_six (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (L : X → X → X → Prop) (f r : X) (R' W' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    let mirror := fun (H' C' : X → X → Prop) =>
      ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
    let sameCube := fun (H' C' : X → X → Prop) =>
      ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
    let closes := fun (H' : X → X → Prop) =>
      ∃ i k q, H' e i ∧ am_star Q e o i k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let fixed := fun (T' : X → X → Prop) => ∃ s, hs_cube Q e o s e ∧ Equivalent T' (am_mul Q e o s)
    let lands := fun (T' H' I' J' U' A' V' : X → X → Prop) =>
      carries T' U' A' V' H' ∨ carries T' U' A' V' I' ∨ carries T' U' A' V' J'
    let stays := fun (T' H' I' J' A' : X → X → Prop) =>
      (lands T' H' I' J' F' A' F' ∨ lands T' H' I' J' F' A' G') ∧
      (lands T' H' I' J' G' A' F' ∨ lands T' H' I' J' G' A' G')
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      read I' J' H' ∧ read J' H' I' ∧
      TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
      TableAction L (AreaOutput Q e o f J')) →
    (∀ T' H' I' C' D' U', TableAction K T' → exactGraph H' → exactGraph I' →
      exactGraph C' → exactGraph D' → PowerSpace Q e o K e U' →
      ¬ (carries T' F' H' U' C' ∧ carries T' G' I' U' D')) →
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      (∀ C', exactGraph C' → (sameCube H' C' ↔
        Equivalent H' C' ∨ Equivalent I' C' ∨ Equivalent J' C')) ∧
      (closes H' ↔ mirror H' H' ∨ mirror H' I' ∨ mirror H' J')) →
    (∀ H' I' J' A' B' C', cycle H' I' J' → read H' I' J' →
      cycle A' B' C' → read A' B' C' →
      (Equivalent H' A' → Equivalent I' B' ∧ Equivalent J' C') ∧
      (mirror H' A' → mirror I' C' ∧ mirror J' B')) →
    (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
      (carries T' F' H' F' C' ∧ carries T' G' H' G' D' ↔
        fixed T' ∧ Equivalent H' C' ∧ Equivalent H' D')) →
    (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
      (carries T' F' H' G' C' ∧ carries T' G' H' F' D' ↔
        fixed (Chain (Reverse W') T') ∧ mirror H' C' ∧ mirror H' D')) →
    (∀ T' H' I' J', TableAction K T' → cycle H' I' J' → read H' I' J' →
      (stays T' H' I' J' H' ∧ stays T' H' I' J' I' ∧ stays T' H' I' J' J' ↔
        fixed T' ∨ (fixed (Chain (Reverse W') T') ∧ closes H'))) := by
  intro cycle read exactGraph mirror sameCube closes carries fixed lands stays
  intro rotate clash cubes order direct exchange T' H' I' J' kt orbit hit
  obtain ⟨goodI,goodJ,_⟩ := rotate H' I' J' orbit hit
  obtain ⟨ph,pi,pj,ih,ji,hj⟩ := orbit
  have orbit : cycle H' I' J' := ⟨ph,pi,pj,ih,ji,hj⟩
  have ci : cycle I' J' H' := ⟨pi,pj,ph,ji,hj,ih⟩
  have cj : cycle J' H' I' := ⟨pj,ph,pi,hj,ih,ji⟩
  have hH : exactGraph H' := ⟨I',J',orbit,hit⟩
  have hI : exactGraph I' := ⟨J',H',ci,goodI⟩
  have hJ : exactGraph J' := ⟨H',I',cj,goodJ⟩
  have closed := (cubes H' I' J' orbit hit).2
  constructor
  · rintro ⟨⟨left,right⟩,_,_⟩
    have target : ∀ U' V', lands T' H' I' J' U' H' V' →
        ∃ C', exactGraph C' ∧ carries T' U' H' V' C' ∧ (mirror H' C' → closes H') := by
      intro U' V' h
      rcases h with a|a|a
      · exact ⟨H',hH,a,fun m => closed.mpr (.inl m)⟩
      · exact ⟨I',hI,a,fun m => closed.mpr (.inr (.inl m))⟩
      exact ⟨J',hJ,a,fun m => closed.mpr (.inr (.inr m))⟩
    rcases left with l|l
    · obtain ⟨C',c,lc,_⟩ := target _ _ l
      rcases right with r|r
      · obtain ⟨D',d,rd,_⟩ := target _ _ r
        exact False.elim (clash _ _ _ _ _ _ kt hH hH c d pf ⟨lc,rd⟩)
      obtain ⟨D',d,rd,_⟩ := target _ _ r
      exact .inl (((direct _ _ _ _ kt hH c d).mp ⟨lc,rd⟩).1)
    obtain ⟨C',c,lc,finish⟩ := target _ _ l
    rcases right with r|r
    · obtain ⟨D',d,rd,_⟩ := target _ _ r
      obtain ⟨sc,hc,_⟩ := (exchange _ _ _ _ kt hH c d).mp ⟨lc,rd⟩
      exact .inr ⟨sc,finish hc⟩
    obtain ⟨D',d,rd,_⟩ := target _ _ r
    exact False.elim (clash _ _ _ _ _ _ kt hH hH c d pg ⟨lc,rd⟩)
  rintro (sc|⟨sc,inside⟩)
  · have keep : ∀ A', exactGraph A' → carries T' F' A' F' A' ∧ carries T' G' A' G' A' :=
      fun A' a => (direct _ _ _ _ kt a a a).mpr ⟨sc,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    obtain ⟨fh,gh⟩ := keep H' hH
    obtain ⟨fi,gi⟩ := keep I' hI
    obtain ⟨fj,gj⟩ := keep J' hJ
    exact ⟨⟨.inl (.inl fh),.inr (.inl gh)⟩,
      ⟨.inl (.inr (.inl fi)),.inr (.inr (.inl gi))⟩,
      ⟨.inl (.inr (.inr fj)),.inr (.inr (.inr gj))⟩⟩
  have turn : ∀ A', exactGraph A' → (mirror A' H' ∨ mirror A' I' ∨ mirror A' J') →
      stays T' H' I' J' A' := by
    intro A' a m
    rcases m with mh|mi|mj
    · obtain ⟨fh,gh⟩ := (exchange _ _ _ _ kt a hH hH).mpr ⟨sc,mh,mh⟩
      exact ⟨.inr (.inl fh),.inl (.inl gh)⟩
    · obtain ⟨fi,gi⟩ := (exchange _ _ _ _ kt a hI hI).mpr ⟨sc,mi,mi⟩
      exact ⟨.inr (.inr (.inl fi)),.inl (.inr (.inl gi))⟩
    obtain ⟨fj,gj⟩ := (exchange _ _ _ _ kt a hJ hJ).mpr ⟨sc,mj,mj⟩
    exact ⟨.inr (.inr (.inr fj)),.inl (.inr (.inr gj))⟩
  have m := closed.mp inside
  refine ⟨turn _ hH m,?_⟩
  rcases m with mh|mi|mj
  · obtain ⟨ij,ji'⟩ := (order _ _ _ _ _ _ orbit hit orbit hit).2 mh
    exact ⟨turn _ hI (.inr (.inr ij)),turn _ hJ (.inr (.inl ji'))⟩
  · obtain ⟨ih',jj⟩ := (order _ _ _ _ _ _ orbit hit ci goodI).2 mi
    exact ⟨turn _ hI (.inl ih'),turn _ hJ (.inr (.inr jj))⟩
  obtain ⟨ii,jh⟩ := (order _ _ _ _ _ _ orbit hit cj goodJ).2 mj
  exact ⟨turn _ hI (.inr (.inl ii)),turn _ hJ (.inl jh)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSharedCases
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

/-- A self-conjugate endpoint and its quarter turn have the same
    norm. The second has conjugate ratio minus one, which cannot
    have cube one. -/
theorem particle_shared_cases (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (R' : X → X → Prop) (Z x y z : X) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let mirror := fun (H' C' : X → X → Prop) =>
      ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
    let closes := fun (H' : X → X → Prop) =>
      ∃ i k q, H' e i ∧ am_star Q e o i k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
      ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
        ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
          Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') →
    (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
      ¬ SameRow Q i k) →
    (∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ mirror H' H' ∧ closes H') ∧
    (∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ ¬ closes H') := by
  intro cycle read mirror closes equation image witness
  obtain ⟨H',I',J',_,_,orbit,hit,_⟩ := witness
  obtain ⟨i,_,_,_,_,_,_,_,n,h,⟨k,ik,prod⟩,tn,rh⟩ := (equation H' I' J' orbit).mp hit
  have rk := am_star_axis w (am_star_rev w ik)
  have nk : NormAt Q e o k n := ⟨i,am_star_rev w ik,aq_comm w prod rk⟩
  obtain ⟨a,b,c,ab,unit,ai,bk⟩ := particle_rephase_half w ⟨k,ik,prod⟩ nk
  have cc := ac_star_product w ab ik ai bk
  have mul := aq_quad w unit prod ai bk am_one_left
  have cn : NormAt Q e o c n := ⟨c,cc,mul⟩
  have rc := am_star_axis w cc
  have nn : ¬ SameRow Q n o := fun no => am_one_live w
    ((am_zero w rh).mpr (.inr ((am_zero w tn).mpr (.inr no))))
  obtain ⟨A',B',C',ca,ga,ec,_⟩ := (image c).mp ⟨n,h,cn,tn,rh⟩
  obtain ⟨p,q,_,_,_,_,_,eg,_,pq,opp,_,_,qp,_⟩ := an_quarter w neg
  obtain ⟨u,pc,_⟩ := am_total w (ad_axis w (am_reverse w qp)) c
  obtain ⟨v,qc,_⟩ := am_total w (ad_axis w qp) c
  have uv := ac_star_product w pq cc pc qc
  have un : NormAt Q e o u n := ⟨v,uv,aq_quad w (am_reverse w qp) mul pc qc am_one_left⟩
  have nu : ¬ SameRow Q u o := fun uo => nn ((norm_zero w un).mpr uo)
  have gu := particle_reassociate w (sign_mul w neg opp) pc qc
  obtain ⟨D',E',U',cd,gd,eu,_⟩ := (image u).mp ⟨n,h,un,tn,rh⟩
  obtain ⟨d,cn',_⟩ := am_total w rc n
  have cube : hs_cube Q e o c d := ⟨n,mul,cn'⟩
  refine ⟨⟨A',B',C',ca,ga,⟨c,c,ec,ec,cc⟩,c,c,d,ec,cc,cube,cube⟩,
    ⟨D',E',U',cd,gd,?_⟩⟩
  rintro ⟨l,s,z,el,ls,lz,sz⟩
  have lu := particle_section_single w kc two three cd.1.1 el eu
  have sv := am_star_congr w ls uv lu
  have gl := am_move w gu am_refl (am_rev lu) (am_rev sv)
  have nl : ¬ SameRow Q l o := fun lo => nu (am_trans (am_rev lu) lo)
  obtain ⟨m,gg,gm⟩ := (particle_shared_ratio w (am_star_axis w ls) nl gl).mp ⟨z,lz,sz⟩
  have me := am_congr w gg (sign_unit w neg) am_refl am_refl
  exact eg (am_congr w gm (am_one_right w (ad_axis w gg)) am_refl me)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSharedFrame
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

/-- Prove the joint action tests for every exact triple in the frame. -/
theorem particle_shared_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (phaseGap : IntrinsicSum Q b Z a) (norm : NormAt Q e o Z t) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (td : am_mul Q e o t d e) (dp : IntrinsicSum Q d p e) (dl' : IntrinsicSum Q d l o)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mn : IntrinsicSum Q m n g) (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m)
    (prod : am_mul Q e o m n e) (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∃ x y z F' G' A' B' R' S',
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
      (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
      (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
      R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
      MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
      BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∃ Φ, ProductReading Q e o K L Φ ∧
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
        (∀ Φ, ProductReading Q e o K L Φ →
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
          (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
          (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
      (∀ H', PowerSpace Q e o K r H' →
        (Coupling Q e o t K (OuterReading Q e o F' H') ∧
          ∀ y, AxisWeight Q e o K L o (fun x z => OuterReading Q e o F' H' x y z)) ∧
        Equivalent (OuterReading Q e o F' H' x) H') ∧
      (∀ H', PowerSpace Q e o K r H' →
        (Coupling Q e o t K (OuterReading Q e o G' H') ∧
          ∀ y, AxisWeight Q e o K L e (fun x z => OuterReading Q e o G' H' x y z)) ∧
        Equivalent (OuterReading Q e o G' H' x) H') ∧
      let cycle := fun (H' I' J' : X → X → Prop) =>
        PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
        SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
      let read := fun (H' I' J' : X → X → Prop) =>
        TableAction K (AreaOutput Q e o f H') ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
      let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
      let apart := fun (H' I' : X → X → Prop) =>
        (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
        (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
        (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
      let live := fun (H' : X → X → Prop) =>
        PowerSpace Q e o K r H' ∧ (∃ i, H' e i ∧ ¬ SameRow Q i o) ∧
        ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e
      let carries := fun (T' U' H' V' C' : X → X → Prop) =>
        ∀ x u y v, T' x u → T' y v → ∀ z,
          OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
      let fixed := fun (T' : X → X → Prop) => ∃ s, hs_cube Q e o s e ∧ Equivalent T' (am_mul Q e o s)
      let mirror := fun (H' C' : X → X → Prop) =>
        ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
      let sameCube := fun (H' C' : X → X → Prop) =>
        ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
      let closes := fun (H' : X → X → Prop) =>
        ∃ i k q, H' e i ∧ am_star Q e o i k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
      let lands := fun (T' H' I' J' U' A' V' : X → X → Prop) =>
        carries T' U' A' V' H' ∨ carries T' U' A' V' I' ∨ carries T' U' A' V' J'
      let stays := fun (T' H' I' J' A' : X → X → Prop) =>
        (lands T' H' I' J' F' A' F' ∨ lands T' H' I' J' F' A' G') ∧
        (lands T' H' I' J' G' A' F' ∨ lands T' H' I' J' G' A' G')
      (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
        ¬ SameRow Q i k) ∧
      (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
        ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
        am_mul Q e o j Z e ∧ am_star Q e o i k ∧
        (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) ∧
      (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
        ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
          ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
            Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        read I' J' H' ∧ read J' H' I' ∧
        TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
        TableAction L (AreaOutput Q e o f J')) ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
          am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
          ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
          apart H' I' ∧ apart I' J' ∧ apart J' H') ∧
      (∀ T' H' I' C' D' U', TableAction K T' → exactGraph H' → exactGraph I' →
        exactGraph C' → exactGraph D' → PowerSpace Q e o K e U' →
        ¬ (carries T' F' H' U' C' ∧ carries T' G' I' U' D')) ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        (∀ C', exactGraph C' → (sameCube H' C' ↔
          Equivalent H' C' ∨ Equivalent I' C' ∨ Equivalent J' C')) ∧
        (closes H' ↔ mirror H' H' ∨ mirror H' I' ∨ mirror H' J')) ∧
      (∀ H' I' J' A' B' C', cycle H' I' J' → read H' I' J' →
        cycle A' B' C' → read A' B' C' →
        (Equivalent H' A' → Equivalent I' B' ∧ Equivalent J' C') ∧
        (mirror H' A' → mirror I' C' ∧ mirror J' B')) ∧
      (∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ mirror H' H' ∧ closes H') ∧
      (∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ ¬ closes H') ∧
      ∃ W', TableAction K W' ∧ TableAction L W' ∧ W' e f ∧ W' f e ∧
      (∀ x y, W' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)) ∧
      (∀ s, hs_cube Q e o s e →
        TableAction K (am_mul Q e o s) ∧ TableAction L (am_mul Q e o s) ∧
        TableAction K (Chain W' (am_mul Q e o s)) ∧ TableAction L (Chain W' (am_mul Q e o s)) ∧
        Equivalent (Chain (Reverse W') (Chain W' (am_mul Q e o s))) (am_mul Q e o s)) ∧
      (∀ H', exactGraph H' → live H' ∧ (∃ U', exactGraph U' ∧ SectionMove W' H' U') ∧
        ∀ C', exactGraph C' → (SectionMove W' H' C' ↔ mirror H' C')) ∧
      (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
        (carries T' F' H' F' C' ∧ carries T' G' H' G' D' ↔
          fixed T' ∧ Equivalent H' C' ∧ Equivalent H' D')) ∧
      (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
        (carries T' F' H' G' C' ∧ carries T' G' H' F' D' ↔
          fixed (Chain (Reverse W') T') ∧ mirror H' C' ∧ mirror H' D')) ∧
      (∀ T' H' I' J', TableAction K T' → cycle H' I' J' → read H' I' J' →
        (stays T' H' I' J' H' ∧ stays T' H' I' J' I' ∧ stays T' H' I' J' J' ↔
          fixed T' ∨ (fixed (Chain (Reverse W') T') ∧ closes H'))) := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,_,_,
    witness,_,_,equation,image,rotate,six⟩ :=
    particle_mean_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' aa bb mn mm nn prod me ne diff
  have means := particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz
  have mixed := particle_cyclic_mixed w two three neg mn row left right means.1
  obtain ⟨_,_,_,_,_,_,_,W',kw,lw,ef,fe,swap⟩ :=
    particle_primitive_swap w kc lp (particle_primitive_basis w) first second
  have reflect := particle_shared_mirror w kc two three first second mixed fe swap Z R' equation image
  have direct := particle_shared_direct w kc lp two three first second hf.1 hg.1 hf.2.2 hg.2.2
    means.1 means.2.2.2.1 (fun H' ph' => (low H' ph').1.1) (fun H' ph' => (high H' ph').1.1) Z
  have both := particle_shared_pair kw swap Q e o f r t x y z Z R' reflect direct
  have ab := (particle_factor_six w ph).1
  have star := ac_star_product w ab ab aa bb
  obtain ⟨yes,no⟩ := particle_shared_cases w kc two three neg R' Z x y z equation image witness
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,?_⟩
  intro cycle read exactGraph apart live carries fixed mirror sameCube closes lands stays
  have clash :
      (∀ T' H' I' C' D' U', TableAction K T' → exactGraph H' → exactGraph I' →
        exactGraph C' → exactGraph D' → PowerSpace Q e o K e U' →
        ¬ (carries T' F' H' U' C' ∧ carries T' G' I' U' D')) := by
    intro T' H' I' C' D' U' kt hH hI _ hD pu
    obtain ⟨_,⟨i,ei,ni⟩,_⟩ := (reflect H' hH).1
    obtain ⟨pd,⟨j,ej,nj⟩,_⟩ := (reflect D' hD).1
    exact particle_shared_clash w kc two three first second kt pu (reflect I' hI).1.1 pd ei ni ej nj
  have cubes := particle_shared_orbit w kc two three roots mm R' F' G' equation image rotate six
  have order := particle_shared_order w kc two three test.1 star prod F' G' six
  have all := particle_shared_six hf.1 hg.1 L f r R' W' rotate clash cubes order both.1 both.2
  exact ⟨witness,equation,image,rotate,six,clash,cubes,order,yes,no,
    W',kw,lw,ef,fe,swap,particle_shared_actions w kc lp two three kw lw,reflect,both.1,both.2,all⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleSharedReturn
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

/-- At each admitted unit, compare six two-input tables under one
    motion. Derive both possible orders and decide when exchange
    returns to the same triple. -/
theorem particle_shared_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ f r t k g h l p d, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t l g ∧ am_mul Q e o t p r ∧ IntrinsicSum Q e l p ∧
      am_mul Q e o t d e ∧ IntrinsicSum Q d l o ∧ IntrinsicSum Q d p e ∧
      ¬ SameRow Q p l ∧ (∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a l ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b l) ∧
      PlaneFrame Q e o e e f ∧
      SharedAtom Q e o K L (PowerSpace Q e o K e) ∧ SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        ∃ Z, IntrinsicSum Q b Z a ∧ NormAt Q e o Z t ∧
          (∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L Z I F R) ∧
        ∃ m n, am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
        ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
        am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) ∧
        ∃ x y z F' G' A' B' R' S',
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
          (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
          (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
          PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
          SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
          (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
          R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
          MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
          MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
          BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
          (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
            (∀ Φ, ProductReading Q e o K L Φ →
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
              (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
              (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
          (∀ H', PowerSpace Q e o K r H' →
            (Coupling Q e o t K (OuterReading Q e o F' H') ∧
              ∀ y, AxisWeight Q e o K L o (fun x z => OuterReading Q e o F' H' x y z)) ∧
            Equivalent (OuterReading Q e o F' H' x) H') ∧
          (∀ H', PowerSpace Q e o K r H' →
            (Coupling Q e o t K (OuterReading Q e o G' H') ∧
              ∀ y, AxisWeight Q e o K L e (fun x z => OuterReading Q e o G' H' x y z)) ∧
            Equivalent (OuterReading Q e o G' H' x) H') ∧
          let cycle := fun (H' I' J' : X → X → Prop) =>
            PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
            SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
          let read := fun (H' I' J' : X → X → Prop) =>
            TableAction K (AreaOutput Q e o f H') ∧
            ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
          let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
          let apart := fun (H' I' : X → X → Prop) =>
            (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
            (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
            (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
          let live := fun (H' : X → X → Prop) =>
            PowerSpace Q e o K r H' ∧ (∃ i, H' e i ∧ ¬ SameRow Q i o) ∧
            ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e
          let carries := fun (T' U' H' V' C' : X → X → Prop) =>
            ∀ x u y v, T' x u → T' y v → ∀ z,
              OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
          let fixed := fun (T' : X → X → Prop) => ∃ s, hs_cube Q e o s e ∧ Equivalent T' (am_mul Q e o s)
          let mirror := fun (H' C' : X → X → Prop) =>
            ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
          let sameCube := fun (H' C' : X → X → Prop) =>
            ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
          let closes := fun (H' : X → X → Prop) =>
            ∃ i k q, H' e i ∧ am_star Q e o i k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
          let lands := fun (T' H' I' J' U' A' V' : X → X → Prop) =>
            carries T' U' A' V' H' ∨ carries T' U' A' V' I' ∨ carries T' U' A' V' J'
          let stays := fun (T' H' I' J' A' : X → X → Prop) =>
            (lands T' H' I' J' F' A' F' ∨ lands T' H' I' J' F' A' G') ∧
            (lands T' H' I' J' G' A' F' ∨ lands T' H' I' J' G' A' G')
          (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
            ¬ SameRow Q i k) ∧
          (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
            ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
            am_mul Q e o j Z e ∧ am_star Q e o i k ∧
            (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) ∧
          (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
            ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
              ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
                Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            read I' J' H' ∧ read J' H' I' ∧
            TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
            TableAction L (AreaOutput Q e o f J')) ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
              am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
              ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
              apart H' I' ∧ apart I' J' ∧ apart J' H') ∧
          (∀ T' H' I' C' D' U', TableAction K T' → exactGraph H' → exactGraph I' →
            exactGraph C' → exactGraph D' → PowerSpace Q e o K e U' →
            ¬ (carries T' F' H' U' C' ∧ carries T' G' I' U' D')) ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            (∀ C', exactGraph C' → (sameCube H' C' ↔
              Equivalent H' C' ∨ Equivalent I' C' ∨ Equivalent J' C')) ∧
            (closes H' ↔ mirror H' H' ∨ mirror H' I' ∨ mirror H' J')) ∧
          (∀ H' I' J' A' B' C', cycle H' I' J' → read H' I' J' →
            cycle A' B' C' → read A' B' C' →
            (Equivalent H' A' → Equivalent I' B' ∧ Equivalent J' C') ∧
            (mirror H' A' → mirror I' C' ∧ mirror J' B')) ∧
          (∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ mirror H' H' ∧ closes H') ∧
          (∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ ¬ closes H') ∧
          ∃ W', TableAction K W' ∧ TableAction L W' ∧ W' e f ∧ W' f e ∧
          (∀ x y, W' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)) ∧
          (∀ s, hs_cube Q e o s e →
            TableAction K (am_mul Q e o s) ∧ TableAction L (am_mul Q e o s) ∧
            TableAction K (Chain W' (am_mul Q e o s)) ∧ TableAction L (Chain W' (am_mul Q e o s)) ∧
            Equivalent (Chain (Reverse W') (Chain W' (am_mul Q e o s))) (am_mul Q e o s)) ∧
          (∀ H', exactGraph H' → live H' ∧ (∃ U', exactGraph U' ∧ SectionMove W' H' U') ∧
            ∀ C', exactGraph C' → (SectionMove W' H' C' ↔ mirror H' C')) ∧
          (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
            (carries T' F' H' F' C' ∧ carries T' G' H' G' D' ↔
              fixed T' ∧ Equivalent H' C' ∧ Equivalent H' D')) ∧
          (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
            (carries T' F' H' G' C' ∧ carries T' G' H' F' D' ↔
              fixed (Chain (Reverse W') T') ∧ mirror H' C' ∧ mirror H' D')) ∧
          (∀ T' H' I' J', TableAction K T' → cycle H' I' J' → read H' I' J' →
            (stays T' H' I' J' H' ∧ stays T' H' I' J' I' ∧ stays T' H' I' J' J' ↔
              fixed T' ∨ (fixed (Chain (Reverse W') T') ∧ closes H')))
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  obtain ⟨d,p,l,td,tp,tl,dp,dl,diff,gap,sum,_⟩ := particle_third_balance w two three neg
  have rl := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dl
  obtain ⟨_,lin,quad,_⟩ := particle_four_atoms w kc lp two three four
  refine ⟨f,r,t,k,g,h,l,p,d,two,three,four,neg,opp,tl,tp,gap,td,dl,dp,diff,sum,
    particle_composition_obstruction w two diff,particle_primitive_basis w,lin,quad,
    sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  obtain ⟨m,bm,aa,_⟩ := particle_trace_phase w ph neg
  obtain ⟨n,an,bb,_⟩ := particle_trace_phase w (sixth_reverse w ph) neg
  obtain ⟨me,ne,dist,mm,nn,mn,roots⟩ := particle_center_roots w ph aa bb
  obtain ⟨s,ms⟩ := add m n
  have mg := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w bm an (sixth_reverse w ph).2.1 ms) neg)).mp ms
  exact ⟨ca,cb,z,bz,norm,graph,m,n,aa,bb,me,ne,dist,mm,nn,mn,roots,
    particle_shared_frame w kc lp two three four neg opp ph bz norm tp tl rl gap roots td dp dl aa bb mg mm nn mn me ne dist⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingColumn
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

/-- A probe of the auxiliary quadratic with coefficients (b,a,c)
    supplies a column of the mixture in order a,b,c. -/
theorem particle_mixing_column (w : rw_marked Q e o f M D₀ P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c)
    (ri : Aligned Q e i) (mi : am_mul Q e o m i v) (ni : am_mul Q e o n i h)
    (read : Blend Q e o m e n o b a c o u) (iu : am_mul Q e o i u d) :
    ∃ A B C Y, am_mul Q e o a i A ∧ am_mul Q e o b v B ∧ am_mul Q e o c h C ∧
      IntrinsicSum Q B C Y ∧ IntrinsicSum Q A Y d := by
  obtain ⟨B,A,C,l,p,s,bv,ai,ch,oo,bc,al,ps⟩ :=
    particle_blend_scale w (particle_blend_swap w rb ra rc (am_null w) read)
      (aq_comm w mi ri) (am_one_right w ri) (aq_comm w ni ri) (am_zero_right w ri) iu
  have lo := am_congr w oo am_zero_left am_refl am_refl
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have sa := (an_group w).single ((ag_rows w am_refl lo am_refl).mp al) (zero A).2
  exact ⟨A,B,C,p,ai,bv,ch,bc,(ag_rows w sa am_refl am_refl).mp (an_swap w ps)⟩


/-- Three readings of one auxiliary graph simultaneously give all
    three coefficients. Scaling and addition use the recovered plane. -/
theorem particle_mixing_chart (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (h : SectionChart Q e o f H' i j k o)
    (s : SectionChart Q e o f I' A j C o)
    (u : SectionChart Q e o f J' B j D o)
    (mi : am_mul Q e o m i A) (ni : am_mul Q e o n i B)
    (nk : am_mul Q e o n k C) (mk : am_mul Q e o m k D)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c)
    (pp : PowerSpace Q e o K r U') (fit : PlaneFit Q e o U' (BlockTwo Q e o f) b a c o)
    (xu : U' x E) (yv : U' y F) (zw : U' z G)
    (iv : am_mul Q e o i F R) (ju : am_mul Q e o j E S) (kw : am_mul Q e o k G T) :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    PowerSpace Q e o K r (mix H' I' J' a b c) ∧ SectionChart Q e o f (mix H' I' J' a b c) R S T o := by
  intro mix
  obtain ⟨a₁,b₁,c₁,p₁,ai,bA,cB,bc₁,sum₁⟩ := particle_mixing_column w ra rb rc ri mi ni
    (particle_cyclic_read w kc two three pp yv fit left) iv
  obtain ⟨a₂,b₂,c₂,p₂,aj,bj,cj,bc₂,sum₂⟩ := particle_mixing_column w ra rb rc rj
    am_one_left am_one_left (particle_cyclic_read w kc two three pp xu fit row) ju
  obtain ⟨a₃,b₃,c₃,p₃,ak,bC,cD,bc₃,sum₃⟩ := particle_mixing_column w ra rb rc rk nk mk
    (particle_cyclic_read w kc two three pp zw fit right) kw
  have space := (particle_power_space w kc lp r).2.1
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have ca := particle_chart_scale w h ai aj ak (am_zero_right w ra)
  have cb := particle_chart_scale w s bA bj bC (am_zero_right w rb)
  have cc := particle_chart_scale w u cB cj cD (am_zero_right w rc)
  exact ⟨space.2 _ _ (space.1 a _ ra ph) (space.2 _ _ (space.1 b _ rb pi) (space.1 c _ rc pj)),
    particle_chart_add w ca (particle_chart_add w cb cc bc₁ bc₂ bc₃ oo) sum₁ sum₂ sum₃ oo⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingBasis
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

/-- Divide the three target coefficients by the live entries and
    interpolate on the recovered probes. Conversely the probes recover
    the three mixture coefficients from agreement on the full graph. -/
theorem particle_mixing_basis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e l)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (onto : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ U', PowerSpace Q e o K r U' ∧ U' x a ∧ U' y b ∧ U' z c)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (h : SectionChart Q e o f H' i j k o)
    (s : SectionChart Q e o f I' A j C o)
    (u : SectionChart Q e o f J' B j D o)
    (mi : am_mul Q e o m i A) (ni : am_mul Q e o n i B)
    (nk : am_mul Q e o n k C) (mk : am_mul Q e o m k D)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (ei : ¬ SameRow Q i o) (ej : ¬ SameRow Q j o) (ek : ¬ SameRow Q k o) :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    let basis := fun (H' I' J' : X → X → Prop) =>
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
      ∀ D', PowerSpace Q e o K r D' →
        ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
          ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
            SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
    basis H' I' J' := by
  intro mix basis
  have space := (particle_power_space w kc lp r).2.1
  have ord : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr
    (.inr (.inr (.inl am_refl)))
  refine ⟨fun a b c ra rb rc => space.2 _ _ (space.1 a _ ra ph)
    (space.2 _ _ (space.1 b _ rb pi) (space.1 c _ rc pj)),?_⟩
  intro D' pd
  obtain ⟨R,S,T,rR,rS,rT,chart⟩ := (particle_block_complete w kc two three pd.1).2.2.1 pd.2
  obtain ⟨F,fi⟩ := ap_divide w ri rR ei
  obtain ⟨E,ej'⟩ := ap_divide w rj rS ej
  obtain ⟨G,gk⟩ := ap_divide w rk rT ek
  obtain ⟨U',pu,xu,yv,zw⟩ := onto E F G (ad_axis w ej') (ad_axis w fi) (ad_axis w gk)
  obtain ⟨b,a,c,rb,ra,rc,fit⟩ := (particle_block_complete w kc two three pu.1).2.2.1 pu.2
  have iv := aq_comm w fi ri
  have ju := aq_comm w ej' rj
  have kw := aq_comm w gk rk
  obtain ⟨pm,mt⟩ := particle_mixing_chart w kc lp two three row left right ph pi pj h s u mi ni nk mk ri rj rk
    ra rb rc pu fit xu yv zw iv ju kw
  have cd := (particle_block_chart w (d:=o)).2.1 chart
  refine ⟨a,b,c,ra,rb,rc,particle_coupling_chart w kc two three four ord pm pd mt cd,?_⟩
  intro a' b' c' ra' rb' rc' eq
  obtain ⟨V',span,power,other⟩ := (particle_block_realize w kc two three).2.1 b' a' c' rb' ra' rc'
  have pv : PowerSpace Q e o K r V' := ⟨span,power⟩
  obtain ⟨E',xe⟩ := (particle_span w kc two three span x).1
  obtain ⟨F',yf⟩ := (particle_span w kc two three span y).1
  obtain ⟨G',zg⟩ := (particle_span w kc two three span z).1
  obtain ⟨_,if',_⟩ := am_total w ri F'
  obtain ⟨_,je',_⟩ := am_total w rj E'
  obtain ⟨_,kg',_⟩ := am_total w rk G'
  obtain ⟨_,ct⟩ := particle_mixing_chart w kc lp two three row left right ph pi pj h s u mi ni nk mk ri rj rk
    ra' rb' rc' pv other xe yf zg if' je' kg'
  obtain ⟨rr,ss,tt,_⟩ := particle_chart_unique w kc two three pd.1 (particle_chart_equiv ct eq) cd
  have uv := unique U' V' E F G pu pv xu yv zw
    (particle_section_rows w kc span xe ((am_cancel w ej je' ju).mpr ss))
    (particle_section_rows w kc span yf ((am_cancel w ei if' iv).mpr rr))
    (particle_section_rows w kc span zg ((am_cancel w ek kg' kw).mpr tt))
  obtain ⟨bb,aa,cc,_⟩ := particle_chart_unique w kc two three span
    (particle_chart_equiv ((particle_block_chart w (d:=o)).2.1 fit) uv)
    ((particle_block_chart w (d:=o)).2.1 other)
  exact ⟨aa,bb,cc⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingThirds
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

/-- Test the measured values themselves at all three probes. The
    two outer weights sum to minus one in either order. -/
theorem particle_mixing_thirds (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (gap : IntrinsicSum Q e l p) (dp : IntrinsicSum Q d p e) (dl : IntrinsicSum Q d l o)
    (sum : ∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o)
    (rm : Aligned Q e m) (rn : Aligned Q e n) :
    Blend Q e o e e e o p l p o e ∧ Blend Q e o m e n o p l p o g ∧
      Blend Q e o n e m o p l p o g := by
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨c,ll,pc⟩ := sum
  obtain ⟨h,lp⟩ := add l p
  have hd := an_unique w (az_rotate w ll lp (an_swap w pc)) (an_swap w dl)
  have ld := (ag_rows w am_refl am_refl hd).mp lp
  obtain ⟨u,pp⟩ := add p p
  have ul := an_swap w (az_rotate w ld pp dp)
  obtain ⟨v,pv⟩ := law.reversible.onto p o
  have gl := az_rotate w (an_swap w neg) gap (zero l).1
  have vl := az_rotate w (an_swap w pv) (an_swap w gl) (zero g).1
  obtain ⟨a,ma,_⟩ := am_total w rm p
  obtain ⟨b,nb,_⟩ := am_total w rn p
  have ab := ad_right w law mn ma nb (sign_mul w neg pv)
  exact ⟨⟨p,l,p,o,u,l,am_one_left,am_one_left,am_one_left,am_zero_left,pp,(zero l).2,ul⟩,
    ⟨a,l,b,o,v,l,ma,am_one_left,nb,am_zero_left,ab,(zero l).2,vl⟩,
    ⟨b,l,a,o,v,l,nb,am_one_left,ma,am_zero_left,an_swap w ab,(zero l).2,vl⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingMeasured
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

/-- Inserting the two measured readings as the three weights
    reverses the endpoints and preserves the entire middle column. -/
theorem particle_mixing_measured (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (h : SectionChart Q e o f H' i j k o)
    (s : SectionChart Q e o f I' A j C o)
    (u : SectionChart Q e o f J' B j D o)
    (mi : am_mul Q e o m i A) (ni : am_mul Q e o n i B)
    (nk : am_mul Q e o n k C) (mk : am_mul Q e o m k D)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k)
    (rl : Aligned Q e l) (rp : Aligned Q e p)
    (middle : Blend Q e o e e e o p l p o e)
    (side : Blend Q e o m e n o p l p o g)
    (other : Blend Q e o n e m o p l p o g)
    (gi : am_mul Q e o g i R) (gk : am_mul Q e o g k T) :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    PowerSpace Q e o K r (mix H' I' J' l p p) ∧ SectionChart Q e o f (mix H' I' J' l p p) R j T o := by
  intro mix
  obtain ⟨U',span,power,fit⟩ := (particle_block_realize w kc two three).2.1 p l p rp rl rp
  have pp : PowerSpace Q e o K r U' := ⟨span,power⟩
  obtain ⟨a,xa,ca⟩ := fit _ _ _ _ _ row
  obtain ⟨b,yb,cb⟩ := fit _ _ _ _ _ left
  obtain ⟨c,zc,cc⟩ := fit _ _ _ _ _ right
  have xe := particle_section_rows w kc span xa (particle_blend_same w ca middle)
  have yg := particle_section_rows w kc span yb (particle_blend_same w cb side)
  have zg := particle_section_rows w kc span zc (particle_blend_same w cc other)
  exact particle_mixing_chart w kc lp two three row left right ph pi pj h s u mi ni nk mk ri rj rk
    rl rp rp pp fit xe yg zg (aq_comm w gi ri) (am_one_right w rj) (aq_comm w gk rk)


/-- The opposite endpoint lies in a different cycle. The existing
    cube test would otherwise make minus one a cube root of one. -/
theorem particle_mixing_separate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (pu : PowerSpace Q e o K r U')
    (ei : H' e i) (eu : U' e u) (ni : ¬ SameRow Q i o)
    (gi : am_mul Q e o g i u) :
    let sameCube := fun (H' C' : X → X → Prop) =>
      ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
    ¬ sameCube H' U' := by
  intro sameCube
  rintro ⟨a,b,q,ea,eb,aq,bq⟩
  have ia := particle_section_single w kc two three ph.1 ei ea
  have ub := particle_section_single w kc two three pu.1 eu eb
  have ga := am_move w gi am_refl ia ub
  have na : ¬ SameRow Q a o := fun ao => ni (am_trans ia ao)
  obtain ⟨m,gg,gm⟩ :=
    (particle_shared_ratio w (particle_section_aligned w kc ph.1 ea) na ga).mp ⟨q,aq,bq⟩
  have me := am_congr w gg (sign_unit w neg) am_refl am_refl
  have eg := am_congr w gm (am_one_right w (ad_axis w gg)) am_refl me
  exact an_not_two w ((ag_rows w am_refl (am_rev eg) am_refl).mp neg)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingOpposite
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

/-- The mixture really passes the original area and product tests.
    An arbitrary pointwise linear combination need not do so. -/
theorem particle_mixing_opposite (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (neg : IntrinsicSum Q e g o) (gi : am_mul Q e o g i u) (gk : am_mul Q e o g k v)
    (jz : am_mul Q e o j Z e) (ik : am_star Q e o i k)
    (size : ∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e)
    (pu : PowerSpace Q e o K r U') (cu : SectionChart Q e o f U' u j v o)
    (R' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    (∀ H', PowerSpace Q e o K r H' → ∃ I' J', cycle H' I' J') →
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    U' e u ∧ exactGraph U' := by
  intro cycle read exactGraph cycles equation
  obtain ⟨a,b,c,_,_,_,fit⟩ := (particle_block_complete w kc two three pu.1).2.2.1 pu.2
  obtain ⟨au,bj,cv,_⟩ := particle_chart_unique w kc two three pu.1
    ((particle_block_chart w (d:=o)).2.1 fit) cu
  have moved : PlaneFit Q e o U' (BlockTwo Q e o f) u j v o := by
    intro x A B C D block
    obtain ⟨q,xq,blend⟩ := fit x A B C D block
    exact ⟨q,xq,particle_blend_move w blend ⟨au,bj,cv,am_refl⟩⟩
  have uv := ac_star_product w (an_self w neg) ik gi gk
  have middle := (mixed U' u j v pu (am_star_axis w uv) (ad_axis w jz)
    (am_star_axis w (am_star_rev w uv)) moved j).mpr am_refl
  obtain ⟨eu,fv⟩ := particle_tripod_ends w kc pu moved
  obtain ⟨n,h,ip,tn,rh⟩ := size
  have up := particle_rephase_negative w neg ((an_left w neg).mp gi) ip
  obtain ⟨V',W',orbit⟩ := cycles U' pu
  exact ⟨eu,V',W',orbit,(equation U' V' W' orbit).mpr ⟨u,j,v,eu,fv,middle,jz,uv,n,h,up,tn,rh⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingPull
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

/-- Read the transverse involution on an arbitrary quadratic. -/
theorem particle_mixing_pull (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e l) (neg : IntrinsicSum Q e g o)
    (kt : TableAction K T') (lt : TableAction L T')
    (carry : ∀ x z a b c, T' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
      FramePoint Q e o f z a c)
    (ph : PowerSpace Q e o K r H') (pu : PowerSpace Q e o K r U')
    (ch : SectionChart Q e o f H' i j k o) (cu : SectionChart Q e o f U' A j B o)
    (gi : am_mul Q e o g i A) (gk : am_mul Q e o g k B) :
    SectionMove T' (SectionScale Q e o g U') H' := by
  have ord : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr
    (.inr (.inr (.inl am_refl)))
  have gg := sign_unit w neg
  have rg := ad_axis w gg
  have ge := am_one_right w rg
  obtain ⟨v,gj,_⟩ := am_total w rg j
  have space := particle_power_space w kc lp r
  obtain ⟨D',pd,mv⟩ := particle_space_pull space kt lt ph
  have pulled : SectionChart Q e o f D' i v k o := by
    intro s x point
    obtain ⟨y,xy⟩ := kt.total x
    obtain ⟨c,gs,_⟩ := am_total w rg s
    obtain ⟨z,hz,ray⟩ := ch c y (carry x y e s c xy point gs)
    exact ⟨z,(mv x y z xy).mpr hz,
      particle_dilate w gg ge gj am_one_left (am_zero_right w rg)
        point.2.1 (aq_comm w gs point.2.1) ray⟩
  have scaled := particle_chart_scale w cu (particle_reassociate w gg gi am_one_left)
    gj (particle_reassociate w gg gk am_one_left) (am_zero_right w rg)
  have eq := particle_coupling_chart w kc two three four ord (space.2.1.1 g _ rg pu) pd scaled pulled
  intro x y xy z
  exact (eq x z).trans (mv x y z xy)


/-- On the two full tables the same involution retains the minus
    sign in the first row and cancels it in the second. -/
theorem particle_mixing_signs (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (ft : MotionGain Q e o T' F' e) (gt : MotionGain Q e o T' G' g)
    (move : SectionMove T' (SectionScale Q e o g U') H') :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    carries T' F' (SectionScale Q e o g U') F' H' ∧ carries T' G' U' G' H' := by
  intro carries
  have gg := sign_unit w neg
  have same : ∀ x u, T' x u → ∀ a, F' x a ↔ F' u a := by
    intro x u xu a
    constructor
    · intro xa
      obtain ⟨b,ub⟩ := (particle_span w kc two three pf.1 u).1
      exact particle_section_rows w kc pf.1 ub
        (am_congr w (ft _ _ _ _ xu xa ub) am_one_left am_refl am_refl)
    intro ua
    obtain ⟨b,xb⟩ := (particle_span w kc two three pf.1 x).1
    exact particle_section_rows w kc pf.1 xb
      (am_congr w am_one_left (ft _ _ _ _ xu xb ua) am_refl am_refl)
  constructor
  · intro x u y v xu yv z
    constructor
    · rintro ⟨a,b,xa,yb,ab⟩
      exact ⟨a,b,(same _ _ xu a).mp xa,(move yv b).mp yb,ab⟩
    rintro ⟨a,b,ua,vb,ab⟩
    exact ⟨a,b,(same _ _ xu a).mpr ua,(move yv b).mpr vb,ab⟩
  intro x u y v xu yv z
  constructor
  · rintro ⟨a,b,xa,yb,ab⟩
    obtain ⟨c,uc⟩ := (particle_span w kc two three pg.1 u).1
    obtain ⟨d,gb,_⟩ := am_total w (ad_axis w gg) b
    exact ⟨c,d,uc,(move yv d).mp ⟨b,yb,gb⟩,aq_quad w gg ab (gt x u a c xu xa uc) gb am_one_left⟩
  rintro ⟨c,d,uc,vd,cd⟩
  obtain ⟨b,yb,gb⟩ := (move yv d).mpr vd
  obtain ⟨a,xa⟩ := (particle_span w kc two three pg.1 x).1
  exact ⟨a,b,xa,yb,aq_quad w gg cd
    (particle_reassociate w gg (gt x u a c xu xa uc) am_one_left)
    (particle_reassociate w gg gb am_one_left) am_one_left⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingCycle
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

/-- The action selects a unique coefficient row at every exact
    triple. The resulting second graph is exact in a different cycle. -/
theorem particle_mixing_cycle (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e q) (neg : IntrinsicSum Q e g o)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R') (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (onto : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ U', PowerSpace Q e o K r U' ∧ U' x a ∧ U' y b ∧ U' z c)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (rl : Aligned Q e l) (rp : Aligned Q e p)
    (middle : Blend Q e o e e e o p l p o e)
    (side : Blend Q e o m e n o p l p o g)
    (other : Blend Q e o n e m o p l p o g)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (high : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o G' H' x) H')
    (kt : TableAction K T') (lt : TableAction L T')
    (carry : ∀ x z a b c, T' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
      FramePoint Q e o f z a c)
    (ft : MotionGain Q e o T' F' e) (gt : MotionGain Q e o T' G' g)
    (Z : X) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    let sameCube := fun (H' C' : X → X → Prop) =>
      ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    let basis := fun (H' I' J' : X → X → Prop) =>
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
      ∀ D', PowerSpace Q e o K r D' →
        ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
          ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
            SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
    (∀ H', PowerSpace Q e o K r H' → ∃ I' J', cycle H' I' J') →
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      basis H' I' J' ∧
      let U' := mix H' I' J' l p p
      exactGraph U' ∧ ¬ sameCube H' U' ∧
      (∀ i, H' e i → ∃ u, U' e u ∧ IntrinsicSum Q i u o) ∧
      carries T' F' (SectionScale Q e o g U') F' H' ∧ carries T' G' U' G' H' ∧
      ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        carries T' G' (mix H' I' J' a b c) G' H' →
        SameRow Q a l ∧ SameRow Q b p ∧ SameRow Q c p) := by
  intro cycle read exactGraph sameCube carries mix basis cycles equation H' I' J' orbit hit
  obtain ⟨i,j,k,ei,fk,hj,jz,ik,size⟩ := (equation H' I' J' orbit).mp hit
  have live : ¬ SameRow Q i o := by
    obtain ⟨_,_,norm,tn,rh⟩ := size
    intro io
    exact am_one_live w ((am_zero w rh).mpr
      (.inr ((am_zero w tn).mpr (.inr ((norm_zero w norm).mpr io)))))
  have lj : ¬ SameRow Q j o := fun jo => am_one_live w ((am_zero w jz).mpr (.inl jo))
  have lk : ¬ SameRow Q k o := by
    intro ko
    have oi := am_star_congr w (am_star_rev w ik) am_star_zero ko
    exact live oi
  have ri := am_star_axis w ik
  have rj := ad_axis w jz
  have rk := am_star_axis w (am_star_rev w ik)
  have rm := ad_axis w mm
  have rn := ad_axis w nn
  obtain ⟨A,mi,_⟩ := am_total w rm i
  obtain ⟨B,ni,_⟩ := am_total w rn i
  obtain ⟨C,nk,_⟩ := am_total w rn k
  obtain ⟨D,mk,_⟩ := am_total w rm k
  obtain ⟨ph,pi,pj,ih,ji,_⟩ := orbit
  have fh := particle_shared_fit w kc two three mixed ph ei fk hj
  have fi := particle_rephase_fit w first second kr ab fr gr aa bb mi nk fh ih
  have fj := particle_rephase_fit w first second kr ab fr gr aa bb
    (particle_reassociate w mm mi ni) (particle_reassociate w nn nk mk) fi ji
  have h := (particle_block_chart w (d:=o)).2.1 fh
  have s := (particle_block_chart w (d:=o)).2.1 fi
  have u := (particle_block_chart w (d:=o)).2.1 fj
  have span := particle_mixing_basis w kc lp two three four row left right unique onto
    ph pi pj h s u mi ni nk mk ri rj rk live lj lk
  refine ⟨span,?_⟩
  intro U'
  have rg := ad_axis w (sign_unit w neg)
  obtain ⟨R,gi,_⟩ := am_total w rg i
  obtain ⟨T,gk,_⟩ := am_total w rg k
  obtain ⟨pu,cu⟩ := particle_mixing_measured w kc lp two three row left right ph pi pj h s u mi ni nk mk ri rj rk
    rl rp middle side other gi gk
  obtain ⟨eu,good⟩ := particle_mixing_opposite w kc two three mixed neg gi gk jz ik size pu cu
    R' cycles equation
  have mv : SectionMove T' (SectionScale Q e o g U') H' := by
    intro x y xy
    exact particle_mixing_pull w kc lp two three four neg kt lt carry ph pu h cu gi gk xy
  obtain ⟨low,upper⟩ := particle_mixing_signs w kc two three neg pf pg ft gt mv
  refine ⟨good,particle_mixing_separate w kc two three neg ph pu ei eu live gi,?_,low,upper,?_⟩
  · intro a ea
    have ia := particle_section_single w kc two three ph.1 ei ea
    exact ⟨R,eu,(ag_rows w ia am_refl am_refl).mp ((an_left w neg).mp gi)⟩
  intro d v c rd rv rc same
  obtain ⟨x',xx'⟩ := kt.total x
  have pm := span.1 d v c rd rv rc
  have eq : Equivalent (mix H' I' J' d v c) U' := by
    intro y z
    obtain ⟨y',yy'⟩ := kt.total y
    exact (high _ pm y z).symm.trans ((same x x' y y' xx' yy' z).trans
      ((upper x x' y y' xx' yy' z).symm.trans (high _ pu y z)))
  obtain ⟨_,_,_,_,_,_,_,only⟩ := span.2 _ pu
  obtain ⟨ad,bv,cc⟩ := only d v c rd rv rc eq
  obtain ⟨al,bp,cp⟩ := only l p p rl rp rp (fun _ _ => Iff.rfl)
  exact ⟨am_trans (am_rev ad) al,am_trans (am_rev bv) bp,am_trans (am_rev cc) cp⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingTurn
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

/-- Recover the two linear gains from the transverse action. -/
theorem particle_mixing_gains (w : rw_marked Q e o f M D₀ P)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (rs : Aligned Q e s)
    (carry : ∀ x z a b c, T' x z → FramePoint Q e o f x a b → am_mul Q e o s b c →
      FramePoint Q e o f z a c) :
    MotionGain Q e o T' F' e ∧ MotionGain Q e o T' G' s := by
  have both : ∀ x y, T' x y → ∃ a b c, ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e a ∧ ap_value Q e o y f c ∧ am_mul Q e o s b c := by
    intro x y xy
    obtain ⟨a,b,point⟩ := particle_frame_at w x
    obtain ⟨c,sb,_⟩ := am_total w rs b
    obtain ⟨_,_,_,cf,out⟩ := carry x y a b c xy point sb
    obtain ⟨ye,yf⟩ := ap_coordinates w out cf point.1
    obtain ⟨ra,_,_,bf,sum⟩ := point
    obtain ⟨xe,xf⟩ := ap_coordinates w sum bf ra
    exact ⟨a,b,c,xe,xf,ye,yf,sb⟩
  constructor
  · intro x y i j xy xi yj
    obtain ⟨a,_,_,xe,_,ye,_⟩ := both x y xy
    exact am_move w (am_one_left (x:=a)) am_refl
      (ap_unique w xe ((first x i).mp xi)) (ap_unique w ye ((first y j).mp yj))
  intro x y i j xy xi yj
  obtain ⟨_,_,_,_,xf,_,yf,sb⟩ := both x y xy
  exact am_move w sb am_refl (ap_unique w xf ((second x i).mp xi)) (ap_unique w yf ((second y j).mp yj))


/-- Composition of gains only requires that the reading be total.
    In particular the same proof works on the linear readings. -/
theorem particle_mixing_chain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K h H')
    (first : MotionGain Q e o R' H' a) (second : MotionGain Q e o S' H' D)
    (Da : am_mul Q e o D a A) :
    MotionGain Q e o (Chain R' S') H' A := by
  rintro x z i k ⟨y,xy,yz⟩ xi zk
  obtain ⟨j,yj⟩ := (particle_span w kc two three ph.1 y).1
  exact am_compose w Da (first x y i j xy xi yj) (second y z j k yz yj zk)


/-- Among all motions fixing the marked point, a nontrivial return
    after two applications forces a unique motion. -/
theorem particle_mixing_turn (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (neg : IntrinsicSum Q e g o)
    (pg : PowerSpace Q e o K e G') :
    let turn := fun (T' : X → X → Prop) =>
      TableAction K T' ∧ T' e e ∧ (∀ x y z, T' x y → T' y z → SameRow Q x z) ∧
      ¬ (∀ x y, T' x y → SameRow Q x y)
    ∃ T', turn T' ∧ TableAction L T' ∧
      (∀ U', turn U' → Equivalent U' T') ∧ MotionGain Q e o T' F' e ∧ MotionGain Q e o T' G' g ∧
      (∀ x z a b c, T' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
        FramePoint Q e o f z a c) := by
  intro turn
  have gg := sign_unit w neg
  have rg := ad_axis w gg
  obtain ⟨T',kt,lt,ee,carry⟩ := particle_transverse w kc lp (i:=g) ⟨g,an_self w neg,gg⟩
  obtain ⟨ft,gt⟩ := particle_mixing_gains w first second rg carry
  have ff := particle_mixing_chain w kc two three pg gt gt gg
  have basis := particle_primitive_basis w
  have gf := (second f e).mpr basis.2.2.1
  have back : ∀ x y z, T' x y → T' y z → SameRow Q x z := by
    intro x y z xy yz
    obtain ⟨a,xa⟩ := pair.1.1 x
    obtain ⟨b,xb⟩ := pair.2.1.1 x
    obtain ⟨c,yc⟩ := pair.1.1 y
    obtain ⟨d,zd⟩ := pair.1.1 z
    obtain ⟨l,zl⟩ := pair.2.1.1 z
    have ax := am_compose w am_one_left (ft _ _ _ _ xy xa yc) (ft _ _ _ _ yz yc zd)
    have bx := ff _ _ _ _ ⟨y,xy,yz⟩ xb zl
    exact frame_separates w basis
      (ap_compat w ((first x a).mp xa) am_refl am_refl (am_congr w am_one_left ax am_refl am_refl))
      ((first z d).mp zd)
      (ap_compat w ((second x b).mp xb) am_refl am_refl (am_congr w am_one_left bx am_refl am_refl))
      ((second z l).mp zl)
  have moved : ¬ ∀ x y, T' x y → SameRow Q x y := by
    intro still
    obtain ⟨u,fu⟩ := kt.total f
    have gu := (second u e).mpr (ap_compat w basis.2.2.1 (still _ _ fu) am_refl am_refl)
    have ge := am_congr w (am_one_right w rg) (gt f u e e fu gf gu) am_refl am_refl
    exact an_not_two w ((ag_rows w am_refl ge am_refl).mp neg)
  refine ⟨T',⟨kt,ee,back,moved⟩,lt,?_,ft,gt,carry⟩
  rintro U' ⟨ku,ue,twice,live⟩
  obtain ⟨s,⟨u,_,su⟩,act⟩ := particle_line_motion w kc lp ku ue
  have rs := ad_axis w su
  obtain ⟨fu,gu⟩ := particle_mixing_gains w first second rs act
  obtain ⟨q,ss,_⟩ := am_total w rs s
  obtain ⟨y,fy⟩ := ku.total f
  obtain ⟨z,yz⟩ := ku.total y
  have gz := (second z e).mpr (ap_compat w basis.2.2.1 (twice _ _ _ fy yz) am_refl am_refl)
  have qe := particle_mixing_chain w kc two three pg gu gu ss f z e e ⟨y,fy,yz⟩ gf gz
  have rq := am_closed w ss rs
  have eq := am_congr w (am_one_right w rq) qe am_refl am_refl
  rcases an_order_two w (am_move w ss am_refl am_refl eq) with es|opp
  · have identity := particle_shared_scalar w kc lp first second ku am_unit fu
      (fun x y a b xy xa yb => am_move w (gu _ _ _ _ xy xa yb) (am_rev es) am_refl am_refl)
    exact False.elim (live (fun x y xy => am_congr w am_one_left ((identity x y).mp xy) am_refl am_refl))
  exact particle_factor_unique w kc lp pair ku kt fu gu ft gt am_refl (an_unique w opp neg)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingCapture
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

/-- A surviving exact pair measures the product of the gain of its
    first reading and the transverse gain. The mean is already fixed. -/
theorem particle_mixing_capture (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j) (Z : X) (R' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let retains := fun (T' U' : X → X → Prop) =>
      ∃ H' C', exactGraph H' ∧ exactGraph C' ∧ carries T' U' H' U' C'
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    (∀ V' U' s a, TableAction K V' →
      (∀ x z a b c, V' x z → FramePoint Q e o f x a b → am_mul Q e o s b c →
        FramePoint Q e o f z a c) → Aligned Q e s → PowerSpace Q e o K e U' → U' x e →
      MotionGain Q e o V' U' a → retains V' U' → am_mul Q e o s a e) := by
  intro cycle read exactGraph carries retains equation V' U' s a kv carry rs pu ux gain
  rintro ⟨H',C',⟨I',J',orbit,hit⟩,⟨A',B',other,good⟩,move⟩
  obtain ⟨i,j,k,ei,fk,hj,jz,_,n,h,norm,tn,rh⟩ := (equation _ _ _ orbit).mp hit
  obtain ⟨p,q,l,ep,fl,cq,qz,_,_⟩ := (equation _ _ _ other).mp good
  have ni : ¬ SameRow Q i o := fun io => am_one_live w
    ((am_zero w rh).mpr (.inr ((am_zero w tn).mpr (.inr ((norm_zero w norm).mpr io)))))
  have nz : ¬ SameRow Q Z o := fun zo => am_one_live w ((am_zero w jz).mpr (.inr zo))
  have nq : ¬ SameRow Q q o := fun qo => am_one_live w ((am_zero w qz).mpr (.inl qo))
  obtain ⟨u,xu⟩ := kv.total x
  obtain ⟨v,ev⟩ := kv.total e
  obtain ⟨b,ub⟩ := (particle_span w kc two three pu.1 u).1
  have ae := gain _ _ _ _ xu ux ub
  have ra := ad_axis w ae
  have ua := particle_section_rows w kc pu.1 ub (am_congr w ae (am_one_right w ra) am_refl am_refl)
  obtain ⟨mv,_⟩ := particle_shared_gain w kc two three pu pu orbit.1 other.1 xu ev ux ua ei ni move
  have fh := particle_shared_fit w kc two three mixed orbit.1 ei fk hj
  have fc := particle_shared_fit w kc two three mixed other.1 ep fl cq
  obtain ⟨P₁,ap,_⟩ := am_total w ra p
  obtain ⟨Q₁,aq,_⟩ := am_total w ra q
  obtain ⟨L₁,al,_⟩ := am_total w ra l
  have chart := particle_chart_scale w ((particle_block_chart w (d:=o)).2.1 fc)
    ap aq al (am_zero_right w ra)
  obtain ⟨m,ss,_⟩ := am_total w rs s
  obtain ⟨d,sm,_⟩ := am_total w rs m
  obtain ⟨Y,sq,_⟩ := am_total w rs Q₁
  obtain ⟨W,ml,_⟩ := am_total w (am_closed w ss rs) L₁
  have pulled : SectionChart Q e o f H' P₁ Y W o := by
    intro a x point
    obtain ⟨y,xy⟩ := kv.total x
    obtain ⟨c,sa,_⟩ := am_total w rs a
    obtain ⟨z,hz,ray⟩ := chart c y (carry x y e a c xy point sa)
    exact ⟨z,(mv xy z).mpr hz,particle_dilate w ss sm sq ml
      (am_zero_right w (am_closed w sm (am_closed w ss rs)))
      point.2.1 (aq_comm w sa point.2.1) ray⟩
  have yj := (particle_chart_unique w kc two three orbit.1.1 pulled
    ((particle_block_chart w (d:=o)).2.1 fh)).2.1
  have yq := am_trans yj (particle_action_cancel w nz jz qz)
  obtain ⟨_,sa,_⟩ := am_total w rs a
  have ge := particle_action_cancel w nq
    (am_move w (am_compose w sa aq sq) am_refl am_refl yq) am_one_left
  exact am_move w sa am_refl am_refl ge

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingSelect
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

/-- Without asking for a period, retaining even one exact pair
    in a row restricts an action fixing the unit. Only the second
    row admits a nonidentity motion, and that motion is forced. -/
theorem particle_mixing_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (fx : F' x e) (gx : G' x e)
    (neg : IntrinsicSum Q e g o)
    (kt : TableAction K T') (ft : MotionGain Q e o T' F' e) (gt : MotionGain Q e o T' G' g) (R' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let retains := fun (T' U' : X → X → Prop) =>
      ∃ H' C', exactGraph H' ∧ exactGraph C' ∧ carries T' U' H' U' C'
    (∀ V' U' s a, TableAction K V' →
      (∀ x z a b c, V' x z → FramePoint Q e o f x a b → am_mul Q e o s b c →
        FramePoint Q e o f z a c) → Aligned Q e s → PowerSpace Q e o K e U' → U' x e →
      MotionGain Q e o V' U' a → retains V' U' → am_mul Q e o s a e) →
    (∃ H', exactGraph H' ∧ Coupling Q e o t K (OuterReading Q e o F' H') ∧
      Coupling Q e o t K (OuterReading Q e o G' H')) →
    retains T' G' →
    (∀ V', TableAction K V' → V' e e →
      (retains V' F' ↔ Equivalent V' (am_mul Q e o e)) ∧
      (retains V' G' ↔ Equivalent V' (am_mul Q e o e) ∨ Equivalent V' T')) := by
  intro cycle read exactGraph carries retains capture ex yes V' kv ve
  obtain ⟨H',good,low,high⟩ := ex
  obtain ⟨s,⟨_,_,prod⟩,carry⟩ := particle_line_motion w kc lp kv ve
  have rs := ad_axis w prod
  obtain ⟨fv,gv⟩ := particle_mixing_gains w first second rs carry
  have same : SameRow Q s e → Equivalent V' (am_mul Q e o e) := by
    intro se
    exact particle_shared_scalar w kc lp first second kv am_unit fv
      (fun x y a b xy xa yb => am_move w (gv _ _ _ _ xy xa yb) se am_refl am_refl)
  have keep : ∀ U', Coupling Q e o t K (OuterReading Q e o U' H') →
      Equivalent V' (am_mul Q e o e) → retains V' U' := by
    intro U' table eq
    have cube : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
    have act := (particle_center_suffices w kc lp two three cube eq).2.2
    exact ⟨H',H',good,good,fun x u y v xu yv z => table.2.2 V' kv act x y u v xu yv z⟩
  constructor
  · refine ⟨?_,keep _ low⟩
    intro matched
    have se := capture V' F' s e kv carry rs pf fx fv matched
    exact same (am_congr w (am_one_right w rs) se am_refl am_refl)
  constructor
  · intro matched
    have ss := capture V' G' s s kv carry rs pg gx gv matched
    rcases an_order_two w ss with es|sg
    · exact .inl (same (am_rev es))
    exact .inr (particle_factor_unique w kc lp pair kv kt fv gv ft gt am_refl (an_unique w sg neg))
  rintro (id|eq)
  · exact keep _ high id
  obtain ⟨U',W',u,v,move⟩ := yes
  exact ⟨U',W',u,v,fun x i y j xi yj z => move x i y j ((eq x i).mp xi) ((eq y j).mp yj) z⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingRows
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

/-- One live table landing anywhere in the first row preserves both
    linear axes. No restriction on the target quadratic is used here. -/
theorem particle_mixing_axes (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (fx : F' x e)
    (kt : TableAction K T') (ph : PowerSpace Q e o K r H') (pc : PowerSpace Q e o K r C')
    (ei : H' e i) (ni : ¬ SameRow Q i o) :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let diagonal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    carries T' F' H' F' C' → diagonal T' := by
  intro carries diagonal hit
  have basis := particle_primitive_basis w
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,ev⟩ := kt.total e
  obtain ⟨s,us⟩ := (particle_span w kc two three pf.1 u).1
  obtain ⟨_,ft⟩ := particle_shared_gain w kc two three pf pf ph pc xu ev fx us ei ni hit
  have flip := ap_swap w basis.2.2.2 am_star_zero
  have blank : ∀ z, T' f z → F' z o := by
    intro z fz
    obtain ⟨b,zb⟩ := (particle_span w kc two three pf.1 z).1
    have sb := ft f z o b fz ((first f o).mpr flip) zb
    exact particle_section_rows w kc pf.1 zb ((am_zero w sb).mpr (.inr am_refl))
  obtain ⟨z,fz⟩ := kt.total f
  obtain ⟨lin,_⟩ := hs_action_linear w kc lp kt
  have zz := lin fz fz basis.2.2.1
  have nz : ¬ SameRow Q z o := fun zo => basis.1 ((ah_anisotropic w zz).mpr zo)
  have ne : ¬ SameRow Q e o := basis.1
  have ze := (first z o).mp (blank z fz)
  have other : ∀ y, T' e y → G' y o := by
    intro y ey
    obtain ⟨_,cy⟩ := (particle_primitive_perp w nz ne ze y).mp (lin fz ey flip)
    exact (second y o).mpr (ap_linear w basis.2.2.2 cy (am_zero_right w (ad_axis w cy)))
  have swap : PlaneFrame Q e o e f e := ⟨basis.1,basis.2.2.1,basis.2.1,flip⟩
  obtain ⟨a,na,fa⟩ := particle_center_axis w kc lp basis first kt blank
  obtain ⟨b,nb,gb⟩ := particle_center_axis w kc lp swap second kt other
  exact ⟨a,b,na,nb,fa,gb⟩


/-- An inverse gain on the second graph compensates the first one
    on the complete table, including vanishing entries. -/
theorem particle_mixing_compensate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K e F')
    (gain : MotionGain Q e o T' F' a) (ab : am_mul Q e o a b e)
    (pd : PowerSpace Q e o K r D')
    (pull : SectionMove T' H' D') :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    PowerSpace Q e o K r (SectionScale Q e o b D') ∧
      carries T' F' H' F' (SectionScale Q e o b D') := by
  intro carries
  have ba := am_reverse w ab
  have rb := ad_axis w ba
  refine ⟨(particle_power_space w kc lp r).2.1.1 b _ rb pd,?_⟩
  intro x u y v xu yv z
  constructor
  · rintro ⟨i,j,xi,yj,ij⟩
    obtain ⟨c,uc⟩ := (particle_span w kc two three pf.1 u).1
    obtain ⟨d,bj,_⟩ := am_total w rb j
    exact ⟨c,d,uc,⟨j,(pull yv j).mp yj,bj⟩,aq_quad w ab ij (gain _ _ _ _ xu xi uc) bj am_one_left⟩
  rintro ⟨c,d,uc,⟨j,vj,bj⟩,cd⟩
  obtain ⟨i,xi⟩ := (particle_span w kc two three pf.1 x).1
  exact ⟨i,j,xi,(pull yv j).mpr vj,aq_quad w ba cd
    (particle_reassociate w ba (gain _ _ _ _ xu xi uc) am_one_left)
    (particle_reassociate w ab bj am_one_left) am_one_left⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingDiagonal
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

/-- The two spaces may be preserved separately. Requiring the same
    quadratic image on each row cuts the motions down to scalars. -/
theorem particle_mixing_rows (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (fx : F' x e) (gx : G' x e)
    (pa : PowerSpace Q e o K r A') (ea : A' e e) :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let diagonal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    let keeps := fun (T' U' : X → X → Prop) =>
      ∀ H', PowerSpace Q e o K r H' → ∃ C', PowerSpace Q e o K r C' ∧ carries T' U' H' U' C'
    let joint := fun (T' : X → X → Prop) =>
      ∀ H', PowerSpace Q e o K r H' → ∃ C', PowerSpace Q e o K r C' ∧
        carries T' F' H' F' C' ∧ carries T' G' H' G' C'
    (∀ T', TableAction K T' →
      (keeps T' F' ∧ keeps T' G' ↔ diagonal T') ∧
      (joint T' ↔ ∃ s, NormAt Q e o s e ∧ Equivalent T' (am_mul Q e o s)) ∧
      ∀ H' C' i, PowerSpace Q e o K r H' → PowerSpace Q e o K r C' →
        H' e i → ¬ SameRow Q i o → carries T' F' H' F' C' → diagonal T') := by
  intro carries diagonal keeps joint T' kt
  have sol : rax_solution Q e K L := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have lt := (hs_same_group sol T').2.mp kt
  have pull : ∀ H', PowerSpace Q e o K r H' →
      ∃ D', PowerSpace Q e o K r D' ∧ SectionMove T' H' D' := by
    intro H' ph
    obtain ⟨D',pd,mv⟩ := particle_space_pull (particle_power_space w kc lp r)
      (hs_action_reverse kt) (hs_action_reverse lt) ph
    exact ⟨D',pd,fun {_ _} uv j => (mv _ _ j uv).symm⟩
  have stable : ∀ U' a, PowerSpace Q e o K e U' → NormAt Q e o a e →
      MotionGain Q e o T' U' a → keeps T' U' := by
    rintro U' a pu ⟨b,_,ab⟩ gain H' ph
    obtain ⟨D',pd,hd⟩ := pull H' ph
    exact ⟨_,particle_mixing_compensate w kc lp two three pu gain ab pd hd⟩
  refine ⟨?_,?_,fun _ _ _ ph pc ei ni hit =>
    particle_mixing_axes w kc lp two three first second pf fx kt ph pc ei ni hit⟩
  · constructor
    · intro kept
      obtain ⟨_,pc,hit⟩ := kept.1 A' pa
      exact particle_mixing_axes w kc lp two three first second pf fx kt pa pc ea (am_one_live w) hit
    rintro ⟨a,b,na,nb,ft,gt⟩
    exact ⟨stable _ _ pf na ft,stable _ _ pg nb gt⟩
  constructor
  · intro both
    obtain ⟨C',pc,left,right⟩ := both A' pa
    obtain ⟨a,b,na,nb,ft,gt⟩ :=
      particle_mixing_axes w kc lp two three first second pf fx kt pa pc ea (am_one_live w) left
    obtain ⟨u,xu⟩ := kt.total x
    obtain ⟨v,ev⟩ := kt.total e
    obtain ⟨s,fs⟩ := (particle_span w kc two three pf.1 u).1
    obtain ⟨l,gl⟩ := (particle_span w kc two three pg.1 u).1
    have ae := ft x u e s xu fx fs
    have be := gt x u e l xu gx gl
    have fa := particle_section_rows w kc pf.1 fs
      (am_congr w ae (am_one_right w (ad_axis w ae)) am_refl am_refl)
    have gb := particle_section_rows w kc pg.1 gl
      (am_congr w be (am_one_right w (ad_axis w be)) am_refl am_refl)
    obtain ⟨one,_⟩ := particle_shared_gain w kc two three pf pf pa pc xu ev fx fa ea (am_one_live w) left
    obtain ⟨two',_⟩ := particle_shared_gain w kc two three pg pg pa pc xu ev gx gb ea (am_one_live w) right
    obtain ⟨c,vc,ac⟩ := (one ev e).mp ea
    obtain ⟨d,vd,bd⟩ := (two' ev e).mp ea
    have nc : ¬ SameRow Q c o := fun co => am_one_live w ((am_zero w ac).mpr (.inr co))
    have ba := particle_action_cancel w nc
      (am_move w bd am_refl (particle_section_single w kc two three pc.1 vd vc) am_refl) ac
    exact ⟨a,na,particle_shared_scalar w kc lp first second kt (ad_axis w ae) ft
      (fun i j m n ij im jn => am_move w (gt _ _ _ _ ij im jn) ba am_refl am_refl)⟩
  rintro ⟨s,⟨b,_,sb⟩,scalar⟩ H' ph
  obtain ⟨D',pd,hd⟩ := pull H' ph
  have power := rpow_one w (ad_axis w sb)
  have f := particle_joint_scalar_gain w kc two three scalar pf power
  have g := particle_joint_scalar_gain w kc two three scalar pg power
  obtain ⟨pc,left⟩ := particle_mixing_compensate w kc lp two three pf f sb pd hd
  exact ⟨_,pc,left,(particle_mixing_compensate w kc lp two three pg g sb pd hd).2⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingCommute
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

/-- All pairs of unit gains occur, uniquely on the full table.
    In particular any two motions preserving the rows commute. -/
theorem particle_mixing_commute (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G') :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let diagonal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    let keeps := fun (T' U' : X → X → Prop) =>
      ∀ H', PowerSpace Q e o K r H' → ∃ C', PowerSpace Q e o K r C' ∧ carries T' U' H' U' C'
    let joint := fun (T' : X → X → Prop) =>
      ∀ H', PowerSpace Q e o K r H' → ∃ C', PowerSpace Q e o K r C' ∧
        carries T' F' H' F' C' ∧ carries T' G' H' G' C'
    (∀ T', TableAction K T' →
      (keeps T' F' ∧ keeps T' G' ↔ diagonal T') ∧
      (joint T' ↔ ∃ s, NormAt Q e o s e ∧ Equivalent T' (am_mul Q e o s)) ∧
      ∀ H' C' i, PowerSpace Q e o K r H' → PowerSpace Q e o K r C' →
        H' e i → ¬ SameRow Q i o → carries T' F' H' F' C' → diagonal T') →
    (∀ a b, NormAt Q e o a e → NormAt Q e o b e → ∃ T', TableAction K T' ∧ TableAction L T' ∧
      MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b ∧
      ∀ U', TableAction K U' → MotionGain Q e o U' F' a → MotionGain Q e o U' G' b → Equivalent T' U') ∧
    (∀ T' U', TableAction K T' → TableAction K U' → keeps T' F' → keeps T' G' →
      keeps U' F' → keeps U' G' → Equivalent (Chain T' U') (Chain U' T')) := by
  intro carries diagonal keeps joint rows
  constructor
  · intro a b na nb
    obtain ⟨A',B',scaled,fa,gb⟩ := particle_factor_scale w kc lp two three pair na nb
    obtain ⟨T',kt,lt,graph,_⟩ := particle_square_motion w kc lp scaled pair
    have ft : MotionGain Q e o T' F' a :=
      fun x y i j xy fi fj => fa x i j fi (((graph x y).mp xy j).1.mpr fj)
    have gt : MotionGain Q e o T' G' b :=
      fun x y i j xy gi gj => gb x i j gi (((graph x y).mp xy j).2.mpr gj)
    exact ⟨T',kt,lt,ft,gt,fun _ ku fu gu =>
      particle_factor_unique w kc lp pair kt ku ft gt fu gu am_refl am_refl⟩
  intro T' U' kt ku tf tg uf ug
  obtain ⟨a,b,⟨_,_,au⟩,⟨_,_,bu⟩,ft,gt⟩ := (rows _ kt).1.mp ⟨tf,tg⟩
  obtain ⟨c,d,⟨_,_,cu⟩,⟨_,_,du⟩,fu,gu⟩ := (rows _ ku).1.mp ⟨uf,ug⟩
  obtain ⟨_,ca,_⟩ := am_total w (ad_axis w cu) a
  obtain ⟨_,db,_⟩ := am_total w (ad_axis w du) b
  exact particle_factor_unique w kc lp pair (action_chain kt ku) (action_chain ku kt)
    (particle_mixing_chain w kc two three pf ft fu ca)
    (particle_mixing_chain w kc two three pg gt gu db)
    (particle_mixing_chain w kc two three pf fu ft (aq_comm w ca (ad_axis w au)))
    (particle_mixing_chain w kc two three pg gu gt (aq_comm w db (ad_axis w bu))) am_refl am_refl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingSix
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

/-- The full two-input test is exhausted by the six entries, in
    every exact basis, with unique scalar rows. -/
theorem particle_mixing_six (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (H' I' J' : X → X → Prop) :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    let basis := fun (H' I' J' : X → X → Prop) =>
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
      ∀ D', PowerSpace Q e o K r D' →
        ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
          ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
            SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
    let six := fun (H' I' J' : X → X → Prop) (a b c d u v : X) =>
      CrossEvaluation Q e o F' G' (mix H' I' J' a b c) (mix H' I' J' d u v)
    basis H' I' J' →
    (∀ a b c d u v, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      Aligned Q e d → Aligned Q e u → Aligned Q e v → Coupling Q e o t K (six H' I' J' a b c d u v)) ∧
    (∀ Φ, Coupling Q e o t K Φ →
      ∃ a b c d u v, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧
        Aligned Q e d ∧ Aligned Q e u ∧ Aligned Q e v ∧
        (∀ x, Equivalent (six H' I' J' a b c d u v x) (Φ x)) ∧
        ∀ A B C D U V, Aligned Q e A → Aligned Q e B → Aligned Q e C →
          Aligned Q e D → Aligned Q e U → Aligned Q e V →
          (∀ x, Equivalent (six H' I' J' A B C D U V x) (Φ x)) →
          SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D ∧ SameRow Q u U ∧ SameRow Q v V) := by
  intro mix basis six h
  have make := fun {H' I' : X → X → Prop} (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') =>
    particle_coupling_realize w kc lp two three select first second ph pi
  constructor
  · intro a b c d u v ra rb rc rd ru rv
    exact (make (h.1 _ _ _ ra rb rc) (h.1 _ _ _ rd ru rv)).1
  intro Φ test
  have rows := ((select Φ).mp test).2
  obtain ⟨a,b,c,ra,rb,rc,ec,left⟩ := h.2 _ (rows e)
  obtain ⟨d,u,v,rd,ru,rv,fv,right⟩ := h.2 _ (rows f)
  obtain ⟨ok,ea,fb⟩ := make (h.1 _ _ _ ra rb rc) (h.1 _ _ _ rd ru rv)
  have eq := particle_coupling_unique w kc two three select ok test
    (fun x z => (ea x z).trans (ec x z)) (fun x z => (fb x z).trans (fv x z))
  refine ⟨a,b,c,d,u,v,ra,rb,rc,rd,ru,rv,eq,?_⟩
  intro A B C D U V rA rB rC rD rU rV same
  obtain ⟨_,ea',fb'⟩ := make (h.1 _ _ _ rA rB rC) (h.1 _ _ _ rD rU rV)
  obtain ⟨aA,bB,cC⟩ := left _ _ _ rA rB rC (fun x z => (ea' x z).symm.trans (same e x z))
  exact ⟨aA,bB,cC,right _ _ _ rD rU rV (fun x z => (fb' x z).symm.trans (same f x z))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingFrame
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

/-- Recover the two spaces and their motions in the same frame. -/
theorem particle_mixing_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (phaseGap : IntrinsicSum Q b Z a) (norm : NormAt Q e o Z t) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (td : am_mul Q e o t d e) (dp : IntrinsicSum Q d p e) (dl' : IntrinsicSum Q d l o)
    (sum : ∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mn : IntrinsicSum Q m n g) (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m)
    (prod : am_mul Q e o m n e) (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∃ x y z F' G' A' B' R' S',
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
      (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
      (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
      R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
      MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
      BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∃ Φ, ProductReading Q e o K L Φ ∧
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
        (∀ Φ, ProductReading Q e o K L Φ →
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
          (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
          (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
      (∀ H', PowerSpace Q e o K r H' →
        (Coupling Q e o t K (OuterReading Q e o F' H') ∧
          ∀ y, AxisWeight Q e o K L o (fun x z => OuterReading Q e o F' H' x y z)) ∧
        Equivalent (OuterReading Q e o F' H' x) H') ∧
      (∀ H', PowerSpace Q e o K r H' →
        (Coupling Q e o t K (OuterReading Q e o G' H') ∧
          ∀ y, AxisWeight Q e o K L e (fun x z => OuterReading Q e o G' H' x y z)) ∧
        Equivalent (OuterReading Q e o G' H' x) H') ∧
      let cycle := fun (H' I' J' : X → X → Prop) =>
        PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
        SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
      let read := fun (H' I' J' : X → X → Prop) =>
        TableAction K (AreaOutput Q e o f H') ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
      let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
      let sameCube := fun (H' C' : X → X → Prop) =>
        ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
      let carries := fun (T' U' H' V' C' : X → X → Prop) =>
        ∀ x u y v, T' x u → T' y v → ∀ z,
          OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
      let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
        SectionAdd Q (SectionScale Q e o a H')
          (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
      let basis := fun (H' I' J' : X → X → Prop) =>
        (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
          PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
        ∀ D', PowerSpace Q e o K r D' →
          ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
            ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
              SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
      let six := fun (H' I' J' : X → X → Prop) (a b c d u v : X) =>
        CrossEvaluation Q e o F' G' (mix H' I' J' a b c) (mix H' I' J' d u v)
      let apart := fun (H' I' : X → X → Prop) =>
        (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
        (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
        (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
      let diagonal := fun (T' : X → X → Prop) =>
        ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
          MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
      let keeps := fun (T' U' : X → X → Prop) =>
        ∀ H', PowerSpace Q e o K r H' → ∃ C', PowerSpace Q e o K r C' ∧ carries T' U' H' U' C'
      let joint := fun (T' : X → X → Prop) =>
        ∀ H', PowerSpace Q e o K r H' → ∃ C', PowerSpace Q e o K r C' ∧
          carries T' F' H' F' C' ∧ carries T' G' H' G' C'
      let retains := fun (T' U' : X → X → Prop) =>
        ∃ H' C', exactGraph H' ∧ exactGraph C' ∧ carries T' U' H' U' C'
      let turn := fun (T' : X → X → Prop) =>
        TableAction K T' ∧ T' e e ∧ (∀ x y z, T' x y → T' y z → SameRow Q x z) ∧
        ¬ (∀ x y, T' x y → SameRow Q x y)
      (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
        ¬ SameRow Q i k) ∧
      (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
        ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
        am_mul Q e o j Z e ∧ am_star Q e o i k ∧
        (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) ∧
      (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
        ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
          ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
            Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        read I' J' H' ∧ read J' H' I' ∧
        TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
        TableAction L (AreaOutput Q e o f J')) ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
          am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
          ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
          apart H' I' ∧ apart I' J' ∧ apart J' H') ∧
      (∀ T', TableAction K T' →
        (keeps T' F' ∧ keeps T' G' ↔ diagonal T') ∧
        (joint T' ↔ ∃ s, NormAt Q e o s e ∧ Equivalent T' (am_mul Q e o s)) ∧
        ∀ H' C' i, PowerSpace Q e o K r H' → PowerSpace Q e o K r C' →
          H' e i → ¬ SameRow Q i o → carries T' F' H' F' C' → diagonal T') ∧
      (∀ a b, NormAt Q e o a e → NormAt Q e o b e → ∃ T', TableAction K T' ∧ TableAction L T' ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b ∧
        ∀ U', TableAction K U' → MotionGain Q e o U' F' a → MotionGain Q e o U' G' b → Equivalent T' U') ∧
      (∀ T' U', TableAction K T' → TableAction K U' → keeps T' F' → keeps T' G' →
        keeps U' F' → keeps U' G' → Equivalent (Chain T' U') (Chain U' T')) ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        (∀ a b c d u v, Aligned Q e a → Aligned Q e b → Aligned Q e c →
          Aligned Q e d → Aligned Q e u → Aligned Q e v → Coupling Q e o t K (six H' I' J' a b c d u v)) ∧
        (∀ Φ, Coupling Q e o t K Φ →
          ∃ a b c d u v, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧
            Aligned Q e d ∧ Aligned Q e u ∧ Aligned Q e v ∧
            (∀ x, Equivalent (six H' I' J' a b c d u v x) (Φ x)) ∧
            ∀ A B C D U V, Aligned Q e A → Aligned Q e B → Aligned Q e C →
              Aligned Q e D → Aligned Q e U → Aligned Q e V →
              (∀ x, Equivalent (six H' I' J' A B C D U V x) (Φ x)) →
              SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D ∧ SameRow Q u U ∧ SameRow Q v V)) ∧
      ∃ T', turn T' ∧ TableAction L T' ∧
        (∀ U', turn U' → Equivalent U' T') ∧ MotionGain Q e o T' F' e ∧ MotionGain Q e o T' G' g ∧
        (∀ x z a b c, T' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
          FramePoint Q e o f z a c) ∧
      (∀ V', TableAction K V' → V' e e →
        (retains V' F' ↔ Equivalent V' (am_mul Q e o e)) ∧
        (retains V' G' ↔ Equivalent V' (am_mul Q e o e) ∨ Equivalent V' T')) ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        basis H' I' J' ∧
        let U' := mix H' I' J' l p p
        exactGraph U' ∧ ¬ sameCube H' U' ∧
        (∀ i, H' e i → ∃ u, U' e u ∧ IntrinsicSum Q i u o) ∧
        carries T' F' (SectionScale Q e o g U') F' H' ∧ carries T' G' U' G' H' ∧
        ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
          carries T' G' (mix H' I' J' a b c) G' H' →
          SameRow Q a l ∧ SameRow Q b p ∧ SameRow Q c p) := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,low,high,_,cycles,
    witness,_,_,equation,image,rotate,six⟩ :=
    particle_mean_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' aa bb mn mm nn prod me ne diff
  have means := particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz
  have mixed := particle_cyclic_mixed w two three neg mn row left right means.1
  have unique := particle_cyclic_unique w kc two three neg mn mm nn prod td row left right
  have rd := ad_axis w (am_reverse w td)
  obtain ⟨U',pu,_,ux,uy,uz⟩ := particle_cyclic_seed w kc two three neg mn td rd row left right
  obtain ⟨V',W',pv,pw,vx,vy,vz,wx,wy,wz,_⟩ :=
    particle_cyclic_rotate w kc lp two three neg test.1 dual.1 cl back xy xz unique pu ux uy uz
  have synth := particle_cyclic_synthesis w kc lp unique pu pv pw ux uy uz vx vy vz wx wy wz
  have onto : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ U', PowerSpace Q e o K r U' ∧ U' x a ∧ U' y b ∧ U' z c := by
    intro a b c ra rb rc
    obtain ⟨ps,xa,yb,zc,_⟩ := synth a b c ra rb rc
    exact ⟨_,ps,xa,yb,zc⟩
  have fe := (first e e).mpr (particle_primitive_basis w).2.1
  have ea := particle_line_unit_product w kc two three pa.1 ff fe fe
  have rows := particle_mixing_rows w kc lp two three first second hf.1 hg.1 hf.2.2 hg.2.2 pa ea
  obtain ⟨all,commute⟩ := particle_mixing_commute w kc lp two three pair hf.1 hg.1 rows
  obtain ⟨T',turn,lt,un,ft,gt,carry⟩ := particle_mixing_turn w kc lp two three pair first second neg hg.1
  obtain ⟨middle,side,other⟩ := particle_mixing_thirds w neg mn gap dp dl' sum (ad_axis w mm) (ad_axis w nn)
  have rp := an_sum_axis w am_unit rl gap
  have force := particle_mixing_cycle w kc lp two three four neg first second test.1 ph.2.2 fr gr aa bb
    mm nn row left right unique onto mixed rl rp middle side other hf.1 hg.1 (fun H' ph' => (high H' ph').2)
    turn.1 lt carry ft gt Z cycles equation
  have capture := particle_mixing_capture w kc two three mixed Z R' equation
  obtain ⟨i,j,v,ri,rj,rv,fit⟩ := (particle_block_complete w kc two three pa.1).2.2.1 pa.2
  obtain ⟨D',E',pd,pe,fa,ga,_⟩ := particle_coupling_shift w kc two three first second pa fit ri rj rv
  have ax := particle_line_unit_product w kc two three pa.1 ff hf.2.2 hf.2.2
  have dx := particle_line_unit_product w kc two three pd.1 fa hf.2.2 ax
  have ex := particle_line_unit_product w kc two three pe.1 ga hg.2.2 ax
  have acts := particle_center_classify w kc lp two three pair hf.1 hg.1 pa pd pe
    hf.2.2 hg.2.2 dx ex ff fa ga roots
  have select := particle_coupling_select w kc two three mm prod me ne diff (fun V' => (acts V').2)
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,low,high,?_⟩
  intro cycle read exactGraph sameCube carries mix basis sixTables apart diagonal keeps joint retains turnTest
  refine ⟨witness,equation,image,rotate,six,rows,all,commute,?_,
    T',turn,lt,un,ft,gt,carry,?_,force⟩
  · intro H' I' J' orbit hit
    exact particle_mixing_six w kc lp two three first second select H' I' J' (force H' I' J' orbit hit).1
  obtain ⟨H',I',J',_,_,orbit,hit,_⟩ := witness
  have live : exactGraph H' := ⟨I',J',orbit,hit⟩
  obtain ⟨_,good,_,_,_,moved,_⟩ := force H' I' J' orbit hit
  exact particle_mixing_select w kc lp two three pair first second hf.1 hg.1 hf.2.2 hg.2.2 neg
    turn.1 ft gt R' capture ⟨H',live,(low H' orbit.1).1.1,(high H' orbit.1).1.1⟩
    ⟨_,H',good,live,moved⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleMixingReturn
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

/-- Every exact triple spans the quadratic readings. Classify motions
    preserving each first reading and recover the unique nonidentity
    motion fixing the unit that retains an exact pair in either row. -/
theorem particle_mixing_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ f r t k g h l p d, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t l g ∧ am_mul Q e o t p r ∧ IntrinsicSum Q e l p ∧
      am_mul Q e o t d e ∧ IntrinsicSum Q d l o ∧ IntrinsicSum Q d p e ∧
      ¬ SameRow Q p l ∧ (∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a l ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b l) ∧
      PlaneFrame Q e o e e f ∧
      SharedAtom Q e o K L (PowerSpace Q e o K e) ∧ SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        ∃ Z, IntrinsicSum Q b Z a ∧ NormAt Q e o Z t ∧
          (∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L Z I F R) ∧
        ∃ m n, am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
        ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
        am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) ∧
        ∃ x y z F' G' A' B' R' S',
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
          (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
          (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
          PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
          SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
          (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
          R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
          MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
          MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
          BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
          (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
            (∀ Φ, ProductReading Q e o K L Φ →
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
              (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
              (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
          (∀ H', PowerSpace Q e o K r H' →
            (Coupling Q e o t K (OuterReading Q e o F' H') ∧
              ∀ y, AxisWeight Q e o K L o (fun x z => OuterReading Q e o F' H' x y z)) ∧
            Equivalent (OuterReading Q e o F' H' x) H') ∧
          (∀ H', PowerSpace Q e o K r H' →
            (Coupling Q e o t K (OuterReading Q e o G' H') ∧
              ∀ y, AxisWeight Q e o K L e (fun x z => OuterReading Q e o G' H' x y z)) ∧
            Equivalent (OuterReading Q e o G' H' x) H') ∧
          let cycle := fun (H' I' J' : X → X → Prop) =>
            PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
            SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
          let read := fun (H' I' J' : X → X → Prop) =>
            TableAction K (AreaOutput Q e o f H') ∧
            ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
          let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
          let sameCube := fun (H' C' : X → X → Prop) =>
            ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
          let carries := fun (T' U' H' V' C' : X → X → Prop) =>
            ∀ x u y v, T' x u → T' y v → ∀ z,
              OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
          let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
            SectionAdd Q (SectionScale Q e o a H')
              (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
          let basis := fun (H' I' J' : X → X → Prop) =>
            (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
            ∀ D', PowerSpace Q e o K r D' →
              ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
                ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
                  SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
          let six := fun (H' I' J' : X → X → Prop) (a b c d u v : X) =>
            CrossEvaluation Q e o F' G' (mix H' I' J' a b c) (mix H' I' J' d u v)
          let apart := fun (H' I' : X → X → Prop) =>
            (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
            (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
            (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
          let diagonal := fun (T' : X → X → Prop) =>
            ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
              MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
          let keeps := fun (T' U' : X → X → Prop) =>
            ∀ H', PowerSpace Q e o K r H' → ∃ C', PowerSpace Q e o K r C' ∧ carries T' U' H' U' C'
          let joint := fun (T' : X → X → Prop) =>
            ∀ H', PowerSpace Q e o K r H' → ∃ C', PowerSpace Q e o K r C' ∧
              carries T' F' H' F' C' ∧ carries T' G' H' G' C'
          let retains := fun (T' U' : X → X → Prop) =>
            ∃ H' C', exactGraph H' ∧ exactGraph C' ∧ carries T' U' H' U' C'
          let turn := fun (T' : X → X → Prop) =>
            TableAction K T' ∧ T' e e ∧ (∀ x y z, T' x y → T' y z → SameRow Q x z) ∧
            ¬ (∀ x y, T' x y → SameRow Q x y)
          (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
            ¬ SameRow Q i k) ∧
          (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
            ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
            am_mul Q e o j Z e ∧ am_star Q e o i k ∧
            (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) ∧
          (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
            ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
              ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
                Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            read I' J' H' ∧ read J' H' I' ∧
            TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
            TableAction L (AreaOutput Q e o f J')) ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
              am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
              ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
              apart H' I' ∧ apart I' J' ∧ apart J' H') ∧
          (∀ T', TableAction K T' →
            (keeps T' F' ∧ keeps T' G' ↔ diagonal T') ∧
            (joint T' ↔ ∃ s, NormAt Q e o s e ∧ Equivalent T' (am_mul Q e o s)) ∧
            ∀ H' C' i, PowerSpace Q e o K r H' → PowerSpace Q e o K r C' →
              H' e i → ¬ SameRow Q i o → carries T' F' H' F' C' → diagonal T') ∧
          (∀ a b, NormAt Q e o a e → NormAt Q e o b e → ∃ T', TableAction K T' ∧ TableAction L T' ∧
            MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b ∧
            ∀ U', TableAction K U' → MotionGain Q e o U' F' a → MotionGain Q e o U' G' b → Equivalent T' U') ∧
          (∀ T' U', TableAction K T' → TableAction K U' → keeps T' F' → keeps T' G' →
            keeps U' F' → keeps U' G' → Equivalent (Chain T' U') (Chain U' T')) ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            (∀ a b c d u v, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              Aligned Q e d → Aligned Q e u → Aligned Q e v → Coupling Q e o t K (six H' I' J' a b c d u v)) ∧
            (∀ Φ, Coupling Q e o t K Φ →
              ∃ a b c d u v, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧
                Aligned Q e d ∧ Aligned Q e u ∧ Aligned Q e v ∧
                (∀ x, Equivalent (six H' I' J' a b c d u v x) (Φ x)) ∧
                ∀ A B C D U V, Aligned Q e A → Aligned Q e B → Aligned Q e C →
                  Aligned Q e D → Aligned Q e U → Aligned Q e V →
                  (∀ x, Equivalent (six H' I' J' A B C D U V x) (Φ x)) →
                  SameRow Q a A ∧ SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D ∧ SameRow Q u U ∧ SameRow Q v V)) ∧
          ∃ T', turn T' ∧ TableAction L T' ∧
            (∀ U', turn U' → Equivalent U' T') ∧ MotionGain Q e o T' F' e ∧ MotionGain Q e o T' G' g ∧
            (∀ x z a b c, T' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
              FramePoint Q e o f z a c) ∧
          (∀ V', TableAction K V' → V' e e →
            (retains V' F' ↔ Equivalent V' (am_mul Q e o e)) ∧
            (retains V' G' ↔ Equivalent V' (am_mul Q e o e) ∨ Equivalent V' T')) ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            basis H' I' J' ∧
            let U' := mix H' I' J' l p p
            exactGraph U' ∧ ¬ sameCube H' U' ∧
            (∀ i, H' e i → ∃ u, U' e u ∧ IntrinsicSum Q i u o) ∧
            carries T' F' (SectionScale Q e o g U') F' H' ∧ carries T' G' U' G' H' ∧
            ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              carries T' G' (mix H' I' J' a b c) G' H' →
              SameRow Q a l ∧ SameRow Q b p ∧ SameRow Q c p)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  obtain ⟨d,p,l,td,tp,tl,dp,dl,diff,gap,sum,_⟩ := particle_third_balance w two three neg
  have rl := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dl
  obtain ⟨_,lin,quad,_⟩ := particle_four_atoms w kc lp two three four
  refine ⟨f,r,t,k,g,h,l,p,d,two,three,four,neg,opp,tl,tp,gap,td,dl,dp,diff,sum,
    particle_composition_obstruction w two diff,particle_primitive_basis w,lin,quad,
    sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  obtain ⟨m,bm,aa,_⟩ := particle_trace_phase w ph neg
  obtain ⟨n,an,bb,_⟩ := particle_trace_phase w (sixth_reverse w ph) neg
  obtain ⟨me,ne,dist,mm,nn,mn,roots⟩ := particle_center_roots w ph aa bb
  obtain ⟨s,ms⟩ := add m n
  have mg := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w bm an (sixth_reverse w ph).2.1 ms) neg)).mp ms
  exact ⟨ca,cb,z,bz,norm,graph,m,n,aa,bb,me,ne,dist,mm,nn,mn,roots,
    particle_mixing_frame w kc lp two three four neg opp ph bz norm tp tl rl gap roots td dp dl sum aa bb mg mm nn mn me ne dist⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRotationKernel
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Fixing a spanning triple fixes every quadratic. The zero lines of
    a square and a mixed product then force equal gains of square one. -/
theorem particle_rotation_kernel (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (fx : F' x e) (gx : G' x e)
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J') :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    let basis := fun (H' I' J' : X → X → Prop) =>
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
      ∀ D', PowerSpace Q e o K r D' →
        ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
          ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
            SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
    basis H' I' J' →
    ∀ T', TableAction K T' →
      (SectionMove T' H' H' ∧ SectionMove T' I' I' ∧ SectionMove T' J' J' ↔
        ∃ a, am_mul Q e o a a e ∧ Equivalent T' (am_mul Q e o a)) := by
  intro mix basis span T' kt
  constructor
  · rintro ⟨mh,mi,mj⟩
    have all : ∀ D', PowerSpace Q e o K r D' → SectionMove T' D' D' := by
      intro D' pd
      obtain ⟨a,b,c,_,_,_,rep,_⟩ := span.2 D' pd
      have mv : SectionMove T' (mix H' I' J' a b c) (mix H' I' J' a b c) :=
        section_add (R:=T')
          (section_scale (R:=T') (F:=H') (G:=H') (a:=a) mh)
          (section_add (R:=T')
            (section_scale (R:=T') (F:=I') (G:=I') (a:=b) mi)
            (section_scale (R:=T') (F:=J') (G:=J') (a:=c) mj))
      intro p q pq z
      exact (rep p z).symm.trans ((mv pq z).trans (rep q z))
    obtain ⟨u,v,frame,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
    have swap : PlaneFrame Q e o e v u :=
      ⟨frame.1,frame.2.2.1,frame.2.1,ap_swap w frame.2.2.2 am_star_zero⟩
    have za := particle_orbit_product_zero w kc two three pf.1 pf.1 pa.1 ff
    have zb := particle_orbit_product_zero w kc two three pf.1 pg.1 pb.1 fg
    have blankF : ∀ z, T' v z → F' z o := by
      intro z vz
      have fv := (first v o).mpr swap.2.2.2
      exact ((za z).mp ((all A' pa vz o).mp ((za v).mpr (.inl fv)))).elim (fun h => h) (fun h => h)
    have blankG : ∀ z, T' u z → G' z o := by
      intro z uz
      have gu := (second u o).mpr frame.2.2.2
      rcases (zb z).mp ((all B' pb uz o).mp ((zb u).mpr (.inr gu))) with l|l
      · have ao := (all A' pa uz o).mpr ((za z).mpr (.inl l))
        have fu := (first u e).mpr frame.2.1
        have au := particle_line_unit_product w kc two three pa.1 ff fu fu
        exact False.elim (frame.1 (particle_section_single w kc two three pa.1 au ao))
      exact l
    obtain ⟨a,⟨_,star,unit⟩,fr⟩ := particle_center_axis w kc lp frame first kt blankF
    obtain ⟨b,⟨_,_,other⟩,gr⟩ := particle_center_axis w kc lp swap second kt blankG
    obtain ⟨y,xy⟩ := kt.total x
    obtain ⟨i,fi⟩ := pair.1.1 y
    obtain ⟨j,gj⟩ := pair.2.1.1 y
    have fy := particle_section_rows w kc pf.1 fi
      (am_congr w (fr x y e i xy fx fi) (am_one_right w (ad_axis w unit)) am_refl am_refl)
    have gy := particle_section_rows w kc pg.1 gj
      (am_congr w (gr x y e j xy gx gj) (am_one_right w (ad_axis w other)) am_refl am_refl)
    have ax := particle_line_unit_product w kc two three pa.1 ff fx fx
    have bx := particle_line_unit_product w kc two three pb.1 fg fx gx
    have aa := ff y a a e fy fy ((all A' pa xy e).mp ax)
    have ab := fg y a b e fy gy ((all B' pb xy e).mp bx)
    have live : ¬ SameRow Q a o := fun ao => am_one_live w ((am_zero w aa).mpr (.inl ao))
    have ba := (am_cancel w live ab aa).mpr am_refl
    have central := hs_phase_central w kc lp star unit (R:=am_mul Q e o a) (fun _ _ => Iff.rfl)
    have self : Equivalent (am_mul Q e o a) (am_mul Q e o a) := fun _ _ => Iff.rfl
    have one := rpow_one w (ad_axis w unit)
    exact ⟨a,aa,particle_factor_unique w kc lp pair kt central.1 fr gr
      (particle_joint_scalar_gain w kc two three self pf one)
      (particle_joint_scalar_gain w kc two three self pg one) am_refl ba⟩
  rintro ⟨a,aa,eq⟩
  have pow := rpow_succ (rpow_one w (ad_axis w aa)) two aa
  have all : ∀ D', PowerSpace Q e o K r D' → SectionMove T' D' D' := by
    intro D' pd
    have gain := particle_joint_scalar_gain w kc two three eq pd pow
    intro x y xy z
    exact (particle_factor_read w kc two three pd.1 (R':=T')).mpr
      (fun x y i j xy fi fj => am_congr w am_one_left (gain x y i j xy fi fj) am_refl am_refl) xy z
  exact ⟨all H' ph,all I' pi,all J' pj⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRotationLift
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Agreement on a spanning triple permits one common sign on the
    whole motion, including every input where one reading vanishes. -/
theorem particle_rotation_lift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o)
    (criterion : ∀ T', TableAction K T' →
      (SectionMove T' H' H' ∧ SectionMove T' I' I' ∧ SectionMove T' J' J' ↔
        ∃ a, am_mul Q e o a a e ∧ Equivalent T' (am_mul Q e o a))) :
    ∀ T' V', TableAction K T' → TableAction K V' →
    ((∀ x y z, T' x y → V' x z → ∀ t,
      (H' y t ↔ H' z t) ∧ (I' y t ↔ I' z t) ∧ (J' y t ↔ J' z t)) ↔
      Equivalent T' V' ∨ Equivalent V' (Chain T' (am_mul Q e o g))) := by
  intro T' V' kt kv
  have kr := action_chain (hs_action_reverse kt) kv
  have lift := criterion _ kr
  constructor
  · intro both
    obtain ⟨a,aa,eq⟩ := lift.mp
      ⟨by rintro y z ⟨x,xy,xz⟩ t; exact (both x y z xy xz t).1,
       by rintro y z ⟨x,xy,xz⟩ t; exact (both x y z xy xz t).2.1,
       by rintro y z ⟨x,xy,xz⟩ t; exact (both x y z xy xz t).2.2⟩
    rcases an_order_two w aa with ea|opp
    · have same : ∀ x y z, T' x y → V' x z → SameRow Q y z :=
        fun x y z xy xz => am_congr w am_one_left ((eq y z).mp ⟨x,xy,xz⟩) ea am_refl
      left
      intro x y
      constructor
      · intro xy
        obtain ⟨z,xz⟩ := kv.total x
        exact kv.respects am_refl ((hs_point_rows w kc lp z y).2.mp (am_rev (same x y z xy xz))) xz
      intro xy
      obtain ⟨z,xz⟩ := kt.total x
      exact kt.respects am_refl ((hs_point_rows w kc lp z y).2.mp (same x z y xz xy)) xz
    right
    have ag := an_unique w opp neg
    intro x z
    constructor
    · intro xz
      obtain ⟨y,xy⟩ := kt.total x
      exact ⟨y,xy,am_move w ((eq y z).mp ⟨x,xy,xz⟩) ag am_refl am_refl⟩
    rintro ⟨y,xy,gy⟩
    obtain ⟨u,xu⟩ := kv.total x
    have uz := am_congr w ((eq y u).mp ⟨x,xy,xu⟩) gy ag am_refl
    exact kv.respects am_refl ((hs_point_rows w kc lp u z).2.mp uz) xu
  have useSign : ∀ a, am_mul Q e o a a e →
      (∀ x y z, T' x y → V' x z → am_mul Q e o a y z) →
      ∀ x y z, T' x y → V' x z → ∀ t,
      (H' y t ↔ H' z t) ∧ (I' y t ↔ I' z t) ∧ (J' y t ↔ J' z t) := by
    intro a aa same
    have eq : Equivalent (Chain (Reverse T') V') (am_mul Q e o a) := by
      intro y z
      constructor
      · rintro ⟨x,xy,xz⟩
        exact same x y z xy xz
      intro az
      obtain ⟨x,xy⟩ := kt.onto y
      obtain ⟨u,xu⟩ := kv.total x
      have uz := am_congr w (same x y u xy xu) az am_refl am_refl
      exact ⟨x,xy,kv.respects am_refl ((hs_point_rows w kc lp u z).2.mp uz) xu⟩
    obtain ⟨mh,mi,mj⟩ := lift.mpr ⟨a,aa,eq⟩
    intro x y z xy xz t
    have yz : Chain (Reverse T') V' y z := ⟨x,xy,xz⟩
    exact ⟨mh yz t,mi yz t,mj yz t⟩
  rintro (eq|eq)
  · apply useSign e am_one_left
    intro x y z xy xz
    exact am_move w am_one_left am_refl am_refl
      ((hs_action_linear w kc lp kv).2.1 ((eq x y).mp xy) xz)
  apply useSign g (sign_unit w neg)
  intro x y z xy xz
  obtain ⟨u,xu,gu⟩ := (eq x z).mp xz
  exact am_move w gu am_refl ((hs_action_linear w kc lp kt).2.1 xu xy) am_refl


/-- Both signs actually occur, and the two lifts differ already at
    an input carried to the unit. -/
theorem particle_rotation_opposite (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o) (kt : TableAction K T') :
    TableAction K (Chain T' (am_mul Q e o g)) ∧ TableAction L (Chain T' (am_mul Q e o g)) ∧
      ¬ Equivalent T' (Chain T' (am_mul Q e o g)) := by
  have gg := sign_unit w neg
  have kg := (hs_phase_central w kc lp (an_self w neg) gg
    (R:=am_mul Q e o g) (fun _ _ => Iff.rfl)).1
  have act := action_chain kt kg
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  refine ⟨act,(hs_same_group sol _).2.mp act,?_⟩
  intro eq
  obtain ⟨x,xe⟩ := kt.onto e
  have xg := (eq x g).mpr ⟨e,xe,am_one_right w (ad_axis w gg)⟩
  have ge := (hs_action_linear w kc lp kt).2.1 xg xe
  exact an_not_two w ((ag_rows w am_refl ge am_refl).mp neg)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRotationSigns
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

/-- The cyclic products give the square on every point, without a
    scale or exchange condition on the starting graph. -/
theorem particle_rotation_signs (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J') :
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let axis := fun (H' I' J' : X → X → Prop) =>
      (∀ x y z, AreaOutput Q e o f H' x y → AreaOutput Q e o f H' y z → IntrinsicSum Q x z o) ∧
      (∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
        wa Q e f o x y a → wa Q e f o u v a) ∧
      MotionGain Q e o (AreaOutput Q e o f H') H' e ∧
      MotionGain Q e o (AreaOutput Q e o f H') I' g ∧ MotionGain Q e o (AreaOutput Q e o f H') J' g
    read H' I' J' → read I' J' H' → read J' H' I' → axis H' I' J' := by
  intro read axis h i j
  have hi := particle_closure_symmetry w kc two three ph pi pj h.2
  have jh := particle_closure_symmetry w kc two three pj ph pi j.2
  have square : ∀ x y z, AreaOutput Q e o f H' x y → AreaOutput Q e o f H' y z →
      IntrinsicSum Q x z o := by
    intro x y z xy yz
    obtain ⟨a,ax⟩ := i.1.onto x
    obtain ⟨b,ab⟩ := h.1.total a
    obtain ⟨c,bc⟩ := j.1.total b
    have cx := particle_area_unique w kc two three pi (j.2 a b c ab bc) ax
    have zc := jh a y b z c (h.2 a x y ax xy) ab yz bc
    exact (ag_rows w cx am_refl am_refl).mp (an_swap w zc)
  have area := particle_turns_area w kc two three neg ph square
  have rg := (an_axis w neg).1
  refine ⟨square,area,?_,?_,?_⟩
  · apply particle_turns_gain w kc two three am_unit ph ph area
    intro x u v p q xu xv up vq
    have pq := an_unique w (square x v q xv vq) (square x u p xu up)
    exact am_move w am_one_left am_refl am_refl pq
  · apply particle_turns_gain w kc two three rg ph pi area
    intro x u v p q xu xv up vq
    exact sign_mul w neg (an_swap w (hi x u v p q xu xv up vq))
  apply particle_turns_gain w kc two three rg ph pj area
  intro x u v p q xu xv up vq
  exact sign_mul w neg (jh x v u q p xv xu vq up)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRotationPick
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

/-- A sign on a section acts on any multiple of that section. -/
theorem particle_rotation_scale (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (p : PowerSpace Q e o K r H') (gain : MotionGain Q e o T' H' g)
    (rg : Aligned Q e g) (ra : Aligned Q e a)
    (xy : T' x y) (xi : H' x i) (ai : am_mul Q e o a i j) (gj : am_mul Q e o g j k) :
    SectionScale Q e o a H' y k := by
  obtain ⟨l,yl⟩ := (particle_span w kc two three p.1 y).1
  obtain ⟨_,ga,_⟩ := am_total w rg a
  exact ⟨l,yl,particle_reassociate w (aq_comm w ga ra) (gain _ _ _ _ xy xi yl)
    (am_compose w ga ai gj)⟩


/-- A live first coefficient allows extraction of its full graph by
    comparing a single section before and after the area motion. -/
theorem particle_rotation_pick (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (kt : TableAction K T') (lt : TableAction L T')
    (gh : MotionGain Q e o T' H' e) (gi : MotionGain Q e o T' I' g)
    (gj : MotionGain Q e o T' J' g)
    (sub : ∀ D', 𝒮 D' → PowerSpace Q e o K r D')
    (lin : LinearFamily Q e o 𝒮)
    (same : ∀ D' E', 𝒮 D' → Equivalent D' E' → 𝒮 E')
    (stable : ∀ D' E', 𝒮 D' → SectionMove T' E' D' → 𝒮 E')
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c)
    (na : ¬ SameRow Q a o) :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    𝒮 (mix H' I' J' a b c) → 𝒮 H' := by
  intro mix mem
  have rg := (an_axis w neg).1
  obtain ⟨D',_,pull⟩ := particle_space_pull (particle_power_space w kc lp r) kt lt (sub _ mem)
  have md : 𝒮 D' := stable _ _ mem (fun {_ _} xy z => pull _ _ z xy)
  obtain ⟨F',_,mf,_,pick⟩ := particle_linear_pair w lin neg am_unit (am_one_live w) mem md
  obtain ⟨d,rd,_,_,_,da,_⟩ := am_inverse w ra na
  have out := lin.1 d _ rd mf
  apply same _ _ out
  apply particle_tripod_equal w kc two three (sub _ out) ph
  intro x
  obtain ⟨y,xy⟩ := kt.total x
  obtain ⟨i,xi⟩ := (particle_span w kc two three ph.1 x).1
  obtain ⟨j,xj⟩ := (particle_span w kc two three pi.1 x).1
  obtain ⟨k,xk⟩ := (particle_span w kc two three pj.1 x).1
  obtain ⟨A,ai,_⟩ := am_total w ra i
  obtain ⟨B,bj,_⟩ := am_total w rb j
  obtain ⟨C,ck,_⟩ := am_total w rc k
  obtain ⟨E,bc⟩ := (an_group w).reversible.toProbeSum.total B C
  obtain ⟨M,ae⟩ := (an_group w).reversible.toProbeSum.total A E
  obtain ⟨P,gb,_⟩ := am_total w rg B
  obtain ⟨S,gc,_⟩ := am_total w rg C
  obtain ⟨W,ge,_⟩ := am_total w rg E
  obtain ⟨N,aw⟩ := (an_group w).reversible.toProbeSum.total A W
  have xm : mix H' I' J' a b c x M := ⟨A,E,⟨i,xi,ai⟩,⟨B,C,⟨j,xj,bj⟩,⟨k,xk,ck⟩,bc⟩,ae⟩
  have xn : D' x N := (pull _ _ N xy).mpr
    ⟨A,W,particle_rotation_scale w kc two three ph gh am_unit ra xy xi ai am_one_left,
      ⟨P,S,particle_rotation_scale w kc two three pi gi rg rb xy xj bj gb,
        particle_rotation_scale w kc two three pj gj rg rc xy xk ck gc,ag_distrib w bc gb gc ge⟩,aw⟩
  have fa := (pick x A E E W M N xm xn am_one_left ge ae aw).1
  exact ⟨i,⟨A,fa,particle_reassociate w da ai am_one_left⟩,xi⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRotationSpan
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

/-- Pulling a mixture along the complementary motion rotates its
    coefficients. No coefficient is divided out here. -/
theorem particle_rotation_shift (w : rw_marked Q e o f M D₀ P)
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J') (a b c : X) :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    SectionMove R' (mix H' I' J' c a b) (mix H' I' J' a b c) := by
  intro mix x y xy d
  have add := (an_group w).reversible.toProbeSum.total
  constructor
  · rintro ⟨C,D,⟨k,hk,ck⟩,⟨A,B,⟨i,ii,ai⟩,⟨j,jj,bj⟩,ab⟩,cd⟩
    obtain ⟨F,bc⟩ := add B C
    exact ⟨A,F,⟨i,(ih xy i).mp ii,ai⟩,
      ⟨B,C,⟨j,(ji xy j).mp jj,bj⟩,⟨k,(hj xy k).mp hk,ck⟩,bc⟩,az_rotate w ab bc (an_swap w cd)⟩
  rintro ⟨A,F,⟨i,hi,ai⟩,⟨B,C,⟨j,ij,bj⟩,⟨k,jk,ck⟩,bc⟩,af⟩
  obtain ⟨D,ab⟩ := add A B
  exact ⟨C,D,⟨k,(hj xy k).mpr jk,ck⟩,
    ⟨A,B,⟨i,(ih xy i).mpr hi,ai⟩,⟨j,(ji xy j).mpr ij,bj⟩,ab⟩,
    az_rotate w (an_swap w bc) (an_swap w ab) (an_swap w af)⟩


/-- These two particular motions already generate the entire quadratic
    family from any live member under linear combinations and agreement. -/
theorem particle_rotation_span (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (kt : TableAction K T') (lt : TableAction L T')
    (gh : MotionGain Q e o T' H' e) (gi : MotionGain Q e o T' I' g)
    (gj : MotionGain Q e o T' J' g) :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    let basis := fun (H' I' J' : X → X → Prop) =>
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
      ∀ D', PowerSpace Q e o K r D' →
        ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
          ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
            SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
    basis H' I' J' →
    (∀ 𝒮 : (X → X → Prop) → Prop, (∀ D', 𝒮 D' → PowerSpace Q e o K r D') →
      LinearFamily Q e o 𝒮 → (∀ D' E', 𝒮 D' → Equivalent D' E' → 𝒮 E') →
      (∀ D' E', 𝒮 D' → SectionMove R' E' D' → 𝒮 E') →
      (∀ D' E', 𝒮 D' → SectionMove T' E' D' → 𝒮 E') →
      LiveFamily Q o 𝒮 → ∀ D', PowerSpace Q e o K r D' → 𝒮 D') := by
  intro mix basis ready 𝒮 sub lin same rot turn live
  obtain ⟨D',x,z,md,xz,nz⟩ := live
  obtain ⟨a,b,c,ra,rb,rc,eq,_⟩ := ready.2 _ (sub _ md)
  have ma : 𝒮 (mix H' I' J' a b c) := same _ _ md (fun u v => (eq u v).symm)
  have mc : 𝒮 (mix H' I' J' c a b) := rot _ _ ma (particle_rotation_shift w (H':=H') (I':=I') (J':=J') (R':=R') ih ji hj a b c)
  have mb : 𝒮 (mix H' I' J' b c a) := rot _ _ mc (particle_rotation_shift w (H':=H') (I':=I') (J':=J') (R':=R') ih ji hj c a b)
  have mh : 𝒮 H' := by
    rcases ro_cases w a with ao|na
    · rcases ro_cases w b with bo|nb
      · rcases ro_cases w c with co|nc
        · obtain ⟨A,D,⟨_,_,ai⟩,⟨B,C,⟨_,_,bj⟩,⟨_,_,ck⟩,bc⟩,ad⟩ := (eq x z).mpr xz
          have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
          have zo := (ag_rows w ((am_zero w bj).mpr (.inl bo)) ((am_zero w ck).mpr (.inl co)) am_refl).mp bc
          have oo := (an_group w).single zo zero
          exact False.elim (nz ((an_group w).single
            ((ag_rows w ((am_zero w ai).mpr (.inl ao)) oo am_refl).mp ad) zero))
        exact particle_rotation_pick w kc lp two three neg ph pi pj kt lt gh gi gj sub lin same turn rc ra rb nc mc
      exact particle_rotation_pick w kc lp two three neg ph pi pj kt lt gh gi gj sub lin same turn rb rc ra nb mb
    exact particle_rotation_pick w kc lp two three neg ph pi pj kt lt gh gi gj sub lin same turn ra rb rc na ma
  have mi := rot _ _ mh ih
  have mj := rot _ _ mi ji
  intro E' pe
  obtain ⟨u,v,h,ru,rv,rh,mv,_⟩ := ready.2 E' pe
  exact same _ _ (lin.2 _ _ (lin.1 u _ ru mh) (lin.2 _ _ (lin.1 v _ rv mi) (lin.1 h _ rh mj))) mv

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRotationArea
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t D x y u v : X}
variable {H' I' J' A' B' C' T' : X → X → Prop}

/-- Pulling a quadratic back through a motion and then moving its area
    output forward introduces exactly one determinant factor. -/
theorem particle_rotation_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kt : TableAction K T') (rd : Aligned Q e D)
    (det : ∀ x y u v a b, T' x u → T' y v → wa Q e f o x y a →
      am_mul Q e o D a b → wa Q e f o u v b)
    (ah : SectionMove T' A' H') (xu : T' x u) (yv : T' y v)
    (xy : AreaOutput Q e o f A' x y) :
    AreaOutput Q e o f (SectionScale Q e o D H') u v := by
  intro l
  obtain ⟨s,sl⟩ := kt.onto l
  obtain ⟨z,i,j,k,d,p,xs,xi,sj,zk,ys,id,pj⟩ := xy s
  obtain ⟨q,zq⟩ := kt.total z
  obtain ⟨a,di,_⟩ := am_total w rd i
  obtain ⟨b,dj,_⟩ := am_total w rd j
  obtain ⟨c,dk,_⟩ := am_total w rd k
  obtain ⟨h,dd,_⟩ := am_total w rd d
  obtain ⟨m,dp,_⟩ := am_total w rd p
  exact ⟨q,a,b,c,h,m,(hs_action_linear w kc lp kt).2.2.1 xu sl zq xs,
    ⟨i,(ah xu i).mp xi,di⟩,⟨j,(ah sl j).mp sj,dj⟩,⟨k,(ah zq k).mp zk,dk⟩,
    det y s v l d h yv sl ys dd,ag_distrib w id di dd dp,ag_distrib w pj dp dj dk⟩


/-- The composition sees two determinant factors while the third
    graph sees one. A preimage of the unit makes cancellation exact. -/
theorem particle_rotation_det (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kt : TableAction K T')
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') (cj : SectionMove T' C' J')
    (kh : TableAction K (AreaOutput Q e o f H')) (ki : TableAction K (AreaOutput Q e o f I'))
    (rule : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f J' x p)
    (pulled : ∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
      AreaOutput Q e o f C' x p) :
    ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a := by
  obtain ⟨d,_,⟨b,_,db⟩,_,det⟩ := particle_alternating_area w kc lp kt
  have rd := ad_axis w db
  have nd : ¬ SameRow Q d o := fun h => am_one_live w ((am_zero w db).mpr (.inl h))
  obtain ⟨n,ne⟩ := kh.onto e
  obtain ⟨u,un⟩ := ki.onto n
  obtain ⟨x,xu⟩ := kt.onto u
  obtain ⟨y,xy,_⟩ := particle_area_total w kc two three pb x
  obtain ⟨z,yz,_⟩ := particle_area_total w kc two three pa y
  obtain ⟨v,yv⟩ := kt.total y
  obtain ⟨p,zp⟩ := kt.total z
  have uv := particle_rotation_transport w kc lp kt rd det bi xu yv xy
  have vp := particle_rotation_transport w kc lp kt rd det ah yv zp yz
  have up := particle_rotation_transport w kc lp kt rd det cj xu zp (pulled x y z xy yz)
  obtain ⟨l,dl,dp⟩ := particle_closure_twice w kc lp two three ph pi rd un ne uv vp
  have ps := (particle_power_space w kc lp r).2.1.1 d J' rd pj
  have eq := particle_area_unique w kc two three ps
    (particle_closure_scale w (rule u n e un ne) dl) up
  have de := am_trans (am_congr w (am_one_right w rd) dl am_refl am_refl)
    ((am_cancel w nd dp dl).mpr (am_rev eq))
  intro a b c h i ac bh ab
  exact det a b c h i i ac bh ab (am_move w am_one_left (am_rev de) am_refl am_refl)


/-- The three pullbacks may be arbitrary quadratic graphs. Their
    ordered product survives exactly for motions preserving signed
    area. These motions also transport all three actions on both faces. -/
theorem particle_rotation_area (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kt : TableAction K T')
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B') (pc : PowerSpace Q e o K r C')
    (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') (cj : SectionMove T' C' J')
    (kh : TableAction K (AreaOutput Q e o f H')) (ki : TableAction K (AreaOutput Q e o f I'))
    (kj : TableAction K (AreaOutput Q e o f J'))
    (rule : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f J' x p) :
    let area := ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a
    let acts := fun (F' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f F') ∧ TableAction L (AreaOutput Q e o f F')
    ((∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
      AreaOutput Q e o f C' x p) ↔ area) ∧ (area → acts A' ∧ acts B' ∧ acts C') := by
  intro area acts
  refine ⟨⟨particle_rotation_det w kc lp two three kt ph pi pj pa pb ah bi cj kh ki rule,
    fun keep => particle_rephase_carry w kc lp kt keep ah bi cj rule⟩,?_⟩
  intro keep
  have rev := hs_action_reverse kt
  have inv : ∀ x y, T' x y ↔ Reverse T' y x := fun _ _ => Iff.rfl
  exact ⟨particle_turns_cycle w kc lp two three kt rev inv keep pa ah kh,
    particle_turns_cycle w kc lp two three kt rev inv keep pb bi ki,
    particle_turns_cycle w kc lp two three kt rev inv keep pc cj kj⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRotationAxes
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

/-- Even commutation up to a common sign forces the opposite
    coordinate to vanish on the image of each axis. The two cases
    use the separation and the sum of the critical phases. -/
theorem particle_rotation_zero (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ph : SixthPair Q e o a b)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y u a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y v a)
    (pg : PowerSpace Q e o K e G')
    (kr : TableAction K R') (kt : TableAction K T')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (cmp : Equivalent (Chain T' R') (Chain R' T') ∨
      Equivalent (Chain R' T') (Chain (Chain T' R') (am_mul Q e o g))) :
    ∀ z, T' u z → G' z o := by
  intro z uz
  obtain ⟨s,us⟩ := kr.total u
  obtain ⟨t',st⟩ := kt.total s
  obtain ⟨c,zc⟩ := (particle_span w kc two three pg.1 z).1
  obtain ⟨p,tp⟩ := (particle_span w kc two three pg.1 t').1
  obtain ⟨star,_,_,ab,_⟩ := particle_factor_six w ph
  have au := particle_factor_eigen w kc lp first kr star ph.2.2 fr us
  have az := (hs_action_linear w kc lp kt).2.2.2 uz st au
  obtain ⟨h,ac,_⟩ := am_total w (ad_axis w az) c
  have hp := ap_unique w (ap_linear w ((second _ _).mp zc) az ac) ((second _ _).mp tp)
  have ap := am_move w ac am_refl am_refl hp
  have ut : Chain R' T' u t' := ⟨s,us,st⟩
  apply particle_section_rows w kc pg.1 zc
  rcases cmp with yes|opp
  · obtain ⟨z',uz',zt⟩ := (yes _ _).mpr ut
    have zz := (hs_action_linear w kc lp kt).2.1 uz uz'
    have cz := (second _ _).mpr (ap_compat w ((second _ _).mp zc) zz am_refl am_refl)
    have bp := gr _ _ _ _ zt cz tp
    rcases ro_cases w c with co|nc
    · exact co
    exact False.elim (ab (particle_action_cancel w nc ap bp))
  obtain ⟨q,⟨z',uz',zq⟩,qt⟩ := (opp _ _).mp ut
  obtain ⟨l,ql⟩ := (particle_span w kc two three pg.1 q).1
  have zz := (hs_action_linear w kc lp kt).2.1 uz uz'
  have cz := (second _ _).mpr (ap_compat w ((second _ _).mp zc) zz am_refl am_refl)
  have bl := gr _ _ _ _ zq cz ql
  obtain ⟨j,gl,_⟩ := am_total w (ad_axis w qt) l
  have jp := ap_unique w (ap_linear w ((second _ _).mp ql) qt gl) ((second _ _).mp tp)
  have lp' := (an_left w neg).mp (am_move w gl am_refl am_refl jp)
  exact (an_group w).single (ad_right w (an_group w) ph.2.1 ap bl am_one_left) (an_swap w lp')


/-- Pullback through a motion that commutes with the cycle up
    to sign preserves both axes and therefore both row spaces. -/
theorem particle_rotation_axes (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ph : SixthPair Q e o a b)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (kr : TableAction K R') (kt : TableAction K T')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (cmp : Equivalent (Chain T' R') (Chain R' T') ∨
      Equivalent (Chain R' T') (Chain (Chain T' R') (am_mul Q e o g))) :
    let diagonal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    diagonal T' := by
  intro diagonal
  have frame := particle_primitive_basis w
  have swap : PlaneFrame Q e o e f e :=
    ⟨frame.1,frame.2.2.1,frame.2.1,ap_swap w frame.2.2.2 am_star_zero⟩
  have bf := particle_rotation_zero w kc lp two three neg (sixth_reverse w ph) second first pf kr kt gr fr cmp
  have bg := particle_rotation_zero w kc lp two three neg ph first second pg kr kt fr gr cmp
  obtain ⟨u,nu,fu⟩ := particle_center_axis w kc lp frame first kt bf
  obtain ⟨v,nv,gv⟩ := particle_center_axis w kc lp swap second kt bg
  exact ⟨u,v,nu,nv,fu,gv⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRotationCycle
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

/-- Preserving the particular cycle amounts to commuting once
    on the three outputs. -/
theorem particle_rotation_intertwine (kr : TableAction K R') (kt : TableAction K T')
    (ih : SectionMove R' I' H') (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') :
    SectionMove R' B' A' ↔
      ∀ x y z, Chain T' R' x y → Chain R' T' x z → ∀ t, H' y t ↔ H' z t := by
  constructor
  · rintro ba x y z ⟨u,xu,uy⟩ ⟨v,xv,vz⟩ t
    exact (ih uy t).symm.trans ((bi xu t).symm.trans ((ba xv t).trans (ah vz t)))
  intro all x v xv t
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨z,vz⟩ := kt.total v
  obtain ⟨y,uy⟩ := kr.total u
  exact (bi xu t).trans ((ih uy t).trans ((all x y z ⟨u,xu,uy⟩ ⟨v,xv,vz⟩ t).trans (ah vz t).symm))


/-- Keeping the original cyclic motion recovers the two axes even
    though we asked only about the quadratic input. -/
theorem particle_rotation_cycle (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ph : SixthPair Q e o a b)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (kr : TableAction K R') (kt : TableAction K T')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B') (pc : PowerSpace Q e o K r C')
    (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') (cj : SectionMove T' C' J') :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let diagonal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    (∀ T' V', TableAction K T' → TableAction K V' →
      ((∀ x y z, T' x y → V' x z → ∀ t,
        (H' y t ↔ H' z t) ∧ (I' y t ↔ I' z t) ∧ (J' y t ↔ J' z t)) ↔
        Equivalent T' V' ∨ Equivalent V' (Chain T' (am_mul Q e o g)))) →
    (cycle A' B' C' ↔ diagonal T') := by
  intro cycle diagonal lift
  have h := particle_rotation_intertwine kr kt ih ah bi
  have i := particle_rotation_intertwine kr kt ji bi cj
  have j := particle_rotation_intertwine kr kt hj cj ah
  constructor
  · rintro ⟨_,_,_,ba,cb,ac⟩
    have cmp := (lift _ _ (action_chain kt kr) (action_chain kr kt)).mp
      (fun x y z xy xz t => ⟨h.mp ba x y z xy xz t,i.mp cb x y z xy xz t,j.mp ac x y z xy xz t⟩)
    exact particle_rotation_axes w kc lp two three neg ph first second pf pg kr kt fr gr cmp
  rintro ⟨u,v,⟨_,_,un⟩,⟨_,_,vn⟩,fu,gv⟩
  obtain ⟨_,au,_⟩ := am_total w (ad_axis w ph.2.2) u
  obtain ⟨_,bv,_⟩ := am_total w ph.1 v
  have eq := particle_factor_unique w kc lp pair (action_chain kt kr) (action_chain kr kt)
    (particle_mixing_chain w kc two three pf fu fr au)
    (particle_mixing_chain w kc two three pg gv gr bv)
    (particle_mixing_chain w kc two three pf fr fu (aq_comm w au (ad_axis w un)))
    (particle_mixing_chain w kc two three pg gr gv (aq_comm w bv (ad_axis w vn))) am_refl am_refl
  have all := (lift _ _ (action_chain kt kr) (action_chain kr kt)).mpr (.inl eq)
  exact ⟨pa,pb,pc,h.mpr (fun x y z a b t => (all x y z a b t).1),
    i.mpr (fun x y z a b t => (all x y z a b t).2.1),j.mpr (fun x y z a b t => (all x y z a b t).2.2)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRotationProduct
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

/-- Reading the area at just the two reference points detects
    the product of the two linear gains. -/
theorem particle_rotation_reciprocal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kt : TableAction K T') :
    let area := fun (T' : X → X → Prop) =>
      ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a
    let diagonal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    let reciprocal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧ am_mul Q e o a b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    diagonal T' ∧ area T' ↔ reciprocal T' := by
  intro area diagonal reciprocal
  constructor
  · rintro ⟨⟨a,b,⟨h,ah,ax⟩,⟨j,bj,bx⟩,fa,gb⟩,keep⟩
    obtain ⟨u,eu⟩ := kt.total e
    obtain ⟨v,fv⟩ := kt.total f
    have ae := particle_factor_eigen w kc lp first kt ah ax fa eu
    have bf := particle_factor_eigen w kc lp second kt bj bx gb fv
    obtain ⟨c,ba,_⟩ := am_total w (ad_axis w bx) a
    have uv := area_scale_right w (wa_scale w (wa_unit w) ae (am_one_right w (ad_axis w ax))) bf ba
    have ce := wa_unique w uv (keep _ _ _ _ _ eu fv (wa_unit w))
    exact ⟨a,b,⟨h,ah,ax⟩,⟨j,bj,bx⟩,am_move w (aq_comm w ba (ad_axis w ax)) am_refl am_refl ce,fa,gb⟩
  rintro ⟨a,b,na,nb,ab,fa,gb⟩
  exact ⟨⟨a,b,na,nb,fa,gb⟩,fun _ _ _ _ _ xu yv xy => particle_closure_area w first second fa gb ab xu yv xy⟩


/-- Transport the ordered product and the cycle separately, then
    compare the restrictions on exactly the same motion. -/
theorem particle_rotation_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (phase : SixthPair Q e o a b)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (H' I' J' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let area := fun (T' : X → X → Prop) =>
      ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a
    let diagonal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    let reciprocal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧ am_mul Q e o a b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    cycle H' I' J' → read H' I' J' → read I' J' H' → read J' H' I' →
    (∀ T' V', TableAction K T' → TableAction K V' →
      ((∀ x y z, T' x y → V' x z → ∀ t,
        (H' y t ↔ H' z t) ∧ (I' y t ↔ I' z t) ∧ (J' y t ↔ J' z t)) ↔
        Equivalent T' V' ∨ Equivalent V' (Chain T' (am_mul Q e o g)))) →
    (∀ T', TableAction K T' → ∀ A' B' C', PowerSpace Q e o K r A' →
      PowerSpace Q e o K r B' → PowerSpace Q e o K r C' →
      SectionMove T' A' H' → SectionMove T' B' I' → SectionMove T' C' J' →
      ((∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
        AreaOutput Q e o f C' x p) ↔ area T') ∧
      (area T' → read A' B' C' ∧ read B' C' A' ∧ read C' A' B' ∧
        TableAction L (AreaOutput Q e o f A') ∧ TableAction L (AreaOutput Q e o f B') ∧
        TableAction L (AreaOutput Q e o f C')) ∧
      (cycle A' B' C' ↔ diagonal T') ∧
      (cycle A' B' C' ∧ read A' B' C' ↔ reciprocal T')) := by
  intro cycle read area diagonal reciprocal orbit h i j lift T' kt A' B' C' pa pb pc ah bi cj
  obtain ⟨ph,pi,pj,ih,ji,hj⟩ := orbit
  obtain ⟨law,act⟩ := particle_rotation_area w kc lp two three kt ph pi pj pa pb pc ah bi cj h.1 i.1 j.1 h.2
  have same := particle_rotation_cycle w kc lp two three neg phase pair first second pf pg kr kt fr gr
    ih ji hj pa pb pc ah bi cj lift
  have both := particle_rotation_reciprocal w kc lp first second kt
  refine ⟨law,?_,same,?_⟩
  · intro keep
    obtain ⟨aa,bb,cc⟩ := act keep
    exact ⟨⟨aa.1,law.mpr keep⟩,
      ⟨bb.1,particle_rephase_carry w kc lp kt keep bi cj ah i.2⟩,
      ⟨cc.1,particle_rephase_carry w kc lp kt keep cj ah bi j.2⟩,aa.2,bb.2,cc.2⟩
  constructor
  · rintro ⟨cy,hit⟩
    exact both.mp ⟨same.mp cy,law.mp hit.2⟩
  intro ok
  obtain ⟨dg,keep⟩ := both.mpr ok
  exact ⟨same.mpr dg,(act keep).1.1,law.mpr keep⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRotationOrder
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

/-- The order of the cycle and the first area map can already
    be read from one output at the unit, even on quadratics. -/
theorem particle_rotation_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (ih : SectionMove R' I' H')
    (kr : TableAction K R') (kt : TableAction K T')
    (gh : MotionGain Q e o T' H' e) (gi : MotionGain Q e o T' I' g)
    (ei : I' e i) (ni : ¬ SameRow Q i o) :
    ∃ x y, Chain R' T' e x ∧ Chain T' R' e y ∧ H' x i ∧ ¬ H' y i := by
  obtain ⟨u,eu⟩ := kr.total e
  obtain ⟨x,ux⟩ := kt.total u
  obtain ⟨v,ev⟩ := kt.total e
  obtain ⟨y,vy⟩ := kr.total v
  obtain ⟨p,xp⟩ := (particle_span w kc two three ph.1 x).1
  have ip := gh u x i p ux ((ih eu i).mp ei) xp
  refine ⟨x,y,⟨u,eu,ux⟩,⟨v,ev,vy⟩,particle_section_rows w kc ph.1 xp
    (am_congr w ip am_one_left am_refl am_refl),?_⟩
  intro yi
  exact an_distinct w neg (particle_action_cancel w ni am_one_left (gi e v i i ev ei ((ih vy i).mpr yi)))


/-- Observing the transported two-input table in one row already
    recovers the whole quadratic pullback, including all zero entries. -/
theorem particle_rotation_row
    (T' : X → X → Prop)
    (first : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o F' H' x) H')
    (ph : PowerSpace Q e o K r H') (pd : PowerSpace Q e o K r D') :
    (∀ a y v z, T' y v →
      (OuterReading Q e o F' D' a y z ↔ OuterReading Q e o F' H' a v z)) ↔ SectionMove T' D' H' := by
  constructor
  · intro all y v yv z
    exact ((first _ pd y z).symm.trans (all x y v z yv)).trans (first _ ph v z)
  intro pull a y v z yv
  constructor
  · rintro ⟨i,j,ai,yj,ij⟩
    exact ⟨i,j,ai,(pull yv j).mp yj,ij⟩
  rintro ⟨i,j,ai,vj,ij⟩
  exact ⟨i,j,ai,(pull yv j).mpr vj,ij⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRotationWitness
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

/-- The first area map preserves every ordered product. The pulled
    readings cannot still be a cycle for the original motion. -/
theorem particle_rotation_witness (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (kr : TableAction K R') (ih : SectionMove R' I' H')
    (ei : I' e i) (ni : ¬ SameRow Q i o)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J') :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let pulled := fun (T' H' I' J' A' B' C' : X → X → Prop) =>
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
      SectionMove T' A' H' ∧ SectionMove T' B' I' ∧ SectionMove T' C' J'
    let axis := fun (H' I' J' : X → X → Prop) =>
      (∀ x y z, AreaOutput Q e o f H' x y → AreaOutput Q e o f H' y z → IntrinsicSum Q x z o) ∧
      (∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
        wa Q e f o x y a → wa Q e f o u v a) ∧
      MotionGain Q e o (AreaOutput Q e o f H') H' e ∧
      MotionGain Q e o (AreaOutput Q e o f H') I' g ∧ MotionGain Q e o (AreaOutput Q e o f H') J' g
    read H' I' J' → read I' J' H' → read J' H' I' →
    TableAction L (AreaOutput Q e o f H') → axis H' I' J' →
    (∃ u v i, Chain R' (AreaOutput Q e o f H') e u ∧ Chain (AreaOutput Q e o f H') R' e v ∧
      H' u i ∧ ¬ H' v i) ∧
    (∃ A' B' C', pulled (AreaOutput Q e o f H') H' I' J' A' B' C' ∧
      read A' B' C' ∧ read B' C' A' ∧ read C' A' B' ∧ ¬ cycle A' B' C') := by
  intro cycle read pulled axis h i' j lh props
  obtain ⟨_,keep,gh,gi,_⟩ := props
  have kt := h.1
  obtain ⟨u,v,ru,rv,ui,nv⟩ := particle_rotation_order w (R':=R') (I':=I') kc two three neg ph ih kr kt gh gi ei ni
  have space := particle_power_space w kc lp r
  obtain ⟨A',pa,p⟩ := particle_space_pull space kt lh ph
  obtain ⟨B',pb,q⟩ := particle_space_pull space kt lh pi
  obtain ⟨C',pc,s⟩ := particle_space_pull space kt lh pj
  have ah : SectionMove (AreaOutput Q e o f H') A' H' := fun {_ _} xy t => p _ _ t xy
  have bi : SectionMove (AreaOutput Q e o f H') B' I' := fun {_ _} xy t => q _ _ t xy
  have cj : SectionMove (AreaOutput Q e o f H') C' J' := fun {_ _} xy t => s _ _ t xy
  obtain ⟨law,act⟩ := particle_rotation_area w kc lp two three kt ph pi pj pa pb pc ah bi cj h.1 i'.1 j.1 h.2
  obtain ⟨aa,bb,cc⟩ := act keep
  refine ⟨⟨u,v,i,ru,rv,ui,nv⟩,A',B',C',⟨pa,pb,pc,ah,bi,cj⟩,⟨aa.1,law.mpr keep⟩,
    ⟨bb.1,particle_rephase_carry w kc lp kt keep bi cj ah i'.2⟩,
    ⟨cc.1,particle_rephase_carry w kc lp kt keep cj ah bi j.2⟩,?_⟩
  rintro ⟨_,_,_,ba,_⟩
  exact nv (((particle_rotation_intertwine kr kt ih ah bi).mp ba e v u rv ru i).mpr ui)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRotationFrame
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

/-- Compare every second-input action in the frame which already
    realizes both first readings and the exact cyclic product. -/
theorem particle_rotation_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (phaseGap : IntrinsicSum Q b Z a) (norm : NormAt Q e o Z t) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (td : am_mul Q e o t d e) (dp : IntrinsicSum Q d p e) (dl' : IntrinsicSum Q d l o)
    (sum : ∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mn : IntrinsicSum Q m n g) (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m)
    (prod : am_mul Q e o m n e) (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∃ x y z F' G' A' B' R' S',
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
      (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
      (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
      R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
      MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
      BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∃ Φ, ProductReading Q e o K L Φ ∧
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
        (∀ Φ, ProductReading Q e o K L Φ →
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
          (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
          (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
      (∀ H', PowerSpace Q e o K r H' →
        (Coupling Q e o t K (OuterReading Q e o F' H') ∧
          ∀ y, AxisWeight Q e o K L o (fun x z => OuterReading Q e o F' H' x y z)) ∧
        Equivalent (OuterReading Q e o F' H' x) H') ∧
      (∀ H', PowerSpace Q e o K r H' →
        (Coupling Q e o t K (OuterReading Q e o G' H') ∧
          ∀ y, AxisWeight Q e o K L e (fun x z => OuterReading Q e o G' H' x y z)) ∧
        Equivalent (OuterReading Q e o G' H' x) H') ∧
      let cycle := fun (H' I' J' : X → X → Prop) =>
        PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
        SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
      let read := fun (H' I' J' : X → X → Prop) =>
        TableAction K (AreaOutput Q e o f H') ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
      let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
        SectionAdd Q (SectionScale Q e o a H')
          (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
      let basis := fun (H' I' J' : X → X → Prop) =>
        (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
          PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
        ∀ D', PowerSpace Q e o K r D' →
          ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
            ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
              SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
      let apart := fun (H' I' : X → X → Prop) =>
        (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
        (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
        (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
      let axis := fun (H' I' J' : X → X → Prop) =>
        (∀ x y z, AreaOutput Q e o f H' x y → AreaOutput Q e o f H' y z → IntrinsicSum Q x z o) ∧
        (∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
          wa Q e f o x y a → wa Q e f o u v a) ∧
        MotionGain Q e o (AreaOutput Q e o f H') H' e ∧
        MotionGain Q e o (AreaOutput Q e o f H') I' g ∧ MotionGain Q e o (AreaOutput Q e o f H') J' g
      let area := fun (T' : X → X → Prop) =>
        ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a
      let diagonal := fun (T' : X → X → Prop) =>
        ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
          MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
      let reciprocal := fun (T' : X → X → Prop) =>
        ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧ am_mul Q e o a b e ∧
          MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
      let pulled := fun (T' H' I' J' A' B' C' : X → X → Prop) =>
        PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
        SectionMove T' A' H' ∧ SectionMove T' B' I' ∧ SectionMove T' C' J'
      let table := fun (T' U' D' H' : X → X → Prop) =>
        ∀ a y v z, T' y v →
          (OuterReading Q e o U' D' a y z ↔ OuterReading Q e o U' H' a v z)
      (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
        ¬ SameRow Q i k) ∧
      (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
        ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
        am_mul Q e o j Z e ∧ am_star Q e o i k ∧
        (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) ∧
      (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
        ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
          ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
            Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        read I' J' H' ∧ read J' H' I' ∧
        TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
        TableAction L (AreaOutput Q e o f J')) ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
          am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
          ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
          apart H' I' ∧ apart I' J' ∧ apart J' H') ∧
      (∀ a b, NormAt Q e o a e → NormAt Q e o b e → ∃ T', TableAction K T' ∧ TableAction L T' ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b ∧
        ∀ U', TableAction K U' → MotionGain Q e o U' F' a → MotionGain Q e o U' G' b → Equivalent T' U') ∧
      (∀ T' U', TableAction K T' → TableAction K U' → diagonal T' → diagonal U' →
        Equivalent (Chain T' U') (Chain U' T')) ∧
      (∀ T', TableAction K T' →
        (∀ H', PowerSpace Q e o K r H' → ∃ D', PowerSpace Q e o K r D' ∧ SectionMove T' D' H') ∧
        (∀ H' D', PowerSpace Q e o K r H' → PowerSpace Q e o K r D' →
          (table T' F' D' H' ↔ SectionMove T' D' H') ∧ (table T' G' D' H' ↔ SectionMove T' D' H')) ∧
        TableAction K (Chain T' (am_mul Q e o g)) ∧ TableAction L (Chain T' (am_mul Q e o g)) ∧
          ¬ Equivalent T' (Chain T' (am_mul Q e o g))) ∧
      area R' ∧
      ∀ H' I' J', cycle H' I' J' → read H' I' J' →
        basis H' I' J' ∧ axis H' I' J' ∧ axis I' J' H' ∧ axis J' H' I' ∧
        (∃ u v i, Chain R' (AreaOutput Q e o f H') e u ∧ Chain (AreaOutput Q e o f H') R' e v ∧
          H' u i ∧ ¬ H' v i) ∧
        (∃ A' B' C', pulled (AreaOutput Q e o f H') H' I' J' A' B' C' ∧
          read A' B' C' ∧ read B' C' A' ∧ read C' A' B' ∧ ¬ cycle A' B' C') ∧
        (∀ 𝒮 : (X → X → Prop) → Prop, (∀ D', 𝒮 D' → PowerSpace Q e o K r D') →
          LinearFamily Q e o 𝒮 → (∀ D' E', 𝒮 D' → Equivalent D' E' → 𝒮 E') →
          (∀ D' E', 𝒮 D' → SectionMove R' E' D' → 𝒮 E') →
          (∀ D' E', 𝒮 D' → SectionMove (AreaOutput Q e o f H') E' D' → 𝒮 E') →
          LiveFamily Q o 𝒮 → ∀ D', PowerSpace Q e o K r D' → 𝒮 D') ∧
        (∀ T' V', TableAction K T' → TableAction K V' →
          ((∀ x y z, T' x y → V' x z → ∀ t,
            (H' y t ↔ H' z t) ∧ (I' y t ↔ I' z t) ∧ (J' y t ↔ J' z t)) ↔
            Equivalent T' V' ∨ Equivalent V' (Chain T' (am_mul Q e o g)))) ∧
        (∀ T', TableAction K T' → ∀ A' B' C', PowerSpace Q e o K r A' →
          PowerSpace Q e o K r B' → PowerSpace Q e o K r C' →
          SectionMove T' A' H' → SectionMove T' B' I' → SectionMove T' C' J' →
          ((∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
            AreaOutput Q e o f C' x p) ↔ area T') ∧
          (area T' → read A' B' C' ∧ read B' C' A' ∧ read C' A' B' ∧
            TableAction L (AreaOutput Q e o f A') ∧ TableAction L (AreaOutput Q e o f B') ∧
            TableAction L (AreaOutput Q e o f C')) ∧
          (cycle A' B' C' ↔ diagonal T') ∧
          (cycle A' B' C' ∧ read A' B' C' ↔ reciprocal T')) := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,low,high,
    witness,equation,image,rotate,six,rows,all,commute,_,_,_,_,_,_,_,_,_,force⟩ :=
    particle_mixing_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' sum aa bb mn mm nn prod me ne diff
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,low,high,?_⟩
  intro cycle read mix basis apart axis area diagonal reciprocal pulled table
  refine ⟨witness,equation,image,rotate,six,all,?_,?_,?_,?_⟩
  · intro T' U' kt ku dt du
    obtain ⟨tf,tg⟩ := (rows _ kt).1.mpr dt
    obtain ⟨uf,ug⟩ := (rows _ ku).1.mpr du
    exact commute _ _ kt ku tf tg uf ug
  · intro T' kt
    have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
    refine ⟨?_,?_,particle_rotation_opposite w kc lp neg kt⟩
    · intro H' power
      obtain ⟨V',pv,move⟩ := particle_space_pull (particle_power_space w kc lp r)
        kt ((hs_same_group sol _).2.mp kt) power
      exact ⟨V',pv,fun {_ _} xy t => move _ _ t xy⟩
    intro H' D' pu pd
    exact ⟨particle_rotation_row T' (fun _ h => (low _ h).2) pu pd,
      particle_rotation_row T' (fun _ h => (high _ h).2) pu pd⟩
  · exact fun _ _ _ _ _ xu yv ax => particle_closure_area w first second fr gr ph.2.2 xu yv ax
  intro H' I' J' orbit hit
  have base := (force H' I' J' orbit hit).1
  obtain ⟨hi,hj,lh,_,_⟩ := rotate H' I' J' orbit hit
  obtain ⟨_,c,_,_,ec,_,_,_,_,_,nc,_⟩ := six H' I' J' orbit hit
  obtain ⟨pu,pv,pw,ih,ji,hj'⟩ := orbit
  have one := particle_rotation_signs w kc two three neg pu pv pw hit hi hj
  have next := particle_rotation_signs w kc two three neg pv pw pu hi hj hit
  have last := particle_rotation_signs w kc two three neg pw pu pv hj hit hi
  obtain ⟨order,example'⟩ := particle_rotation_witness w kc lp two three neg test.1 ih ec nc pu pv pw hit hi hj lh one
  have criterion := particle_rotation_kernel w kc lp two three pair hf.1 hg.1 pa pb hf.2.2 hg.2.2
    ff fg pu pv pw base
  have lift := particle_rotation_lift w kc lp neg criterion
  exact ⟨base,one,next,last,order,example',
    particle_rotation_span w kc lp two three neg pu pv pw ih ji hj' hit.1 lh one.2.2.1
      one.2.2.2.1 one.2.2.2.2 base,
    lift,particle_rotation_product w kc lp two three neg ph pair first second hf.1 hg.1 test.1 fr gr
      H' I' J' ⟨pu,pv,pw,ih,ji,hj'⟩ hit hi hj lift⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRotationReturn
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

/-- At every admitted unit the area test preserves the product. The
    fixed cyclic motion imposes a separate restriction. -/
theorem particle_rotation_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ f r t k g h l p d, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t l g ∧ am_mul Q e o t p r ∧ IntrinsicSum Q e l p ∧
      am_mul Q e o t d e ∧ IntrinsicSum Q d l o ∧ IntrinsicSum Q d p e ∧
      ¬ SameRow Q p l ∧ (∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a l ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b l) ∧
      PlaneFrame Q e o e e f ∧
      SharedAtom Q e o K L (PowerSpace Q e o K e) ∧ SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        ∃ Z, IntrinsicSum Q b Z a ∧ NormAt Q e o Z t ∧
          (∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L Z I F R) ∧
        ∃ m n, am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
        ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
        am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) ∧
        ∃ x y z F' G' A' B' R' S',
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
          (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
          (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
          PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
          SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
          (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
          R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
          MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
          MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
          BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
          (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
            (∀ Φ, ProductReading Q e o K L Φ →
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
              (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
              (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
          (∀ H', PowerSpace Q e o K r H' →
            (Coupling Q e o t K (OuterReading Q e o F' H') ∧
              ∀ y, AxisWeight Q e o K L o (fun x z => OuterReading Q e o F' H' x y z)) ∧
            Equivalent (OuterReading Q e o F' H' x) H') ∧
          (∀ H', PowerSpace Q e o K r H' →
            (Coupling Q e o t K (OuterReading Q e o G' H') ∧
              ∀ y, AxisWeight Q e o K L e (fun x z => OuterReading Q e o G' H' x y z)) ∧
            Equivalent (OuterReading Q e o G' H' x) H') ∧
          let cycle := fun (H' I' J' : X → X → Prop) =>
            PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
            SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
          let read := fun (H' I' J' : X → X → Prop) =>
            TableAction K (AreaOutput Q e o f H') ∧
            ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
          let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
            SectionAdd Q (SectionScale Q e o a H')
              (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
          let basis := fun (H' I' J' : X → X → Prop) =>
            (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
              PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
            ∀ D', PowerSpace Q e o K r D' →
              ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
                ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
                  SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
          let apart := fun (H' I' : X → X → Prop) =>
            (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
            (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
            (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
          let axis := fun (H' I' J' : X → X → Prop) =>
            (∀ x y z, AreaOutput Q e o f H' x y → AreaOutput Q e o f H' y z → IntrinsicSum Q x z o) ∧
            (∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
              wa Q e f o x y a → wa Q e f o u v a) ∧
            MotionGain Q e o (AreaOutput Q e o f H') H' e ∧
            MotionGain Q e o (AreaOutput Q e o f H') I' g ∧ MotionGain Q e o (AreaOutput Q e o f H') J' g
          let area := fun (T' : X → X → Prop) =>
            ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a
          let diagonal := fun (T' : X → X → Prop) =>
            ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
              MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
          let reciprocal := fun (T' : X → X → Prop) =>
            ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧ am_mul Q e o a b e ∧
              MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
          let pulled := fun (T' H' I' J' A' B' C' : X → X → Prop) =>
            PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
            SectionMove T' A' H' ∧ SectionMove T' B' I' ∧ SectionMove T' C' J'
          let table := fun (T' U' D' H' : X → X → Prop) =>
            ∀ a y v z, T' y v →
              (OuterReading Q e o U' D' a y z ↔ OuterReading Q e o U' H' a v z)
          (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
            ¬ SameRow Q i k) ∧
          (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
            ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
            am_mul Q e o j Z e ∧ am_star Q e o i k ∧
            (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) ∧
          (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
            ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
              ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
                Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            read I' J' H' ∧ read J' H' I' ∧
            TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
            TableAction L (AreaOutput Q e o f J')) ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
              am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
              ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
              apart H' I' ∧ apart I' J' ∧ apart J' H') ∧
          (∀ a b, NormAt Q e o a e → NormAt Q e o b e → ∃ T', TableAction K T' ∧ TableAction L T' ∧
            MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b ∧
            ∀ U', TableAction K U' → MotionGain Q e o U' F' a → MotionGain Q e o U' G' b → Equivalent T' U') ∧
          (∀ T' U', TableAction K T' → TableAction K U' → diagonal T' → diagonal U' →
            Equivalent (Chain T' U') (Chain U' T')) ∧
          (∀ T', TableAction K T' →
            (∀ H', PowerSpace Q e o K r H' → ∃ D', PowerSpace Q e o K r D' ∧ SectionMove T' D' H') ∧
            (∀ H' D', PowerSpace Q e o K r H' → PowerSpace Q e o K r D' →
              (table T' F' D' H' ↔ SectionMove T' D' H') ∧ (table T' G' D' H' ↔ SectionMove T' D' H')) ∧
            TableAction K (Chain T' (am_mul Q e o g)) ∧ TableAction L (Chain T' (am_mul Q e o g)) ∧
              ¬ Equivalent T' (Chain T' (am_mul Q e o g))) ∧
          area R' ∧
          ∀ H' I' J', cycle H' I' J' → read H' I' J' →
            basis H' I' J' ∧ axis H' I' J' ∧ axis I' J' H' ∧ axis J' H' I' ∧
            (∃ u v i, Chain R' (AreaOutput Q e o f H') e u ∧ Chain (AreaOutput Q e o f H') R' e v ∧
              H' u i ∧ ¬ H' v i) ∧
            (∃ A' B' C', pulled (AreaOutput Q e o f H') H' I' J' A' B' C' ∧
              read A' B' C' ∧ read B' C' A' ∧ read C' A' B' ∧ ¬ cycle A' B' C') ∧
            (∀ 𝒮 : (X → X → Prop) → Prop, (∀ D', 𝒮 D' → PowerSpace Q e o K r D') →
              LinearFamily Q e o 𝒮 → (∀ D' E', 𝒮 D' → Equivalent D' E' → 𝒮 E') →
              (∀ D' E', 𝒮 D' → SectionMove R' E' D' → 𝒮 E') →
              (∀ D' E', 𝒮 D' → SectionMove (AreaOutput Q e o f H') E' D' → 𝒮 E') →
              LiveFamily Q o 𝒮 → ∀ D', PowerSpace Q e o K r D' → 𝒮 D') ∧
            (∀ T' V', TableAction K T' → TableAction K V' →
              ((∀ x y z, T' x y → V' x z → ∀ t,
                (H' y t ↔ H' z t) ∧ (I' y t ↔ I' z t) ∧ (J' y t ↔ J' z t)) ↔
                Equivalent T' V' ∨ Equivalent V' (Chain T' (am_mul Q e o g)))) ∧
            (∀ T', TableAction K T' → ∀ A' B' C', PowerSpace Q e o K r A' →
              PowerSpace Q e o K r B' → PowerSpace Q e o K r C' →
              SectionMove T' A' H' → SectionMove T' B' I' → SectionMove T' C' J' →
              ((∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
                AreaOutput Q e o f C' x p) ↔ area T') ∧
              (area T' → read A' B' C' ∧ read B' C' A' ∧ read C' A' B' ∧
                TableAction L (AreaOutput Q e o f A') ∧ TableAction L (AreaOutput Q e o f B') ∧
                TableAction L (AreaOutput Q e o f C')) ∧
              (cycle A' B' C' ↔ diagonal T') ∧
              (cycle A' B' C' ∧ read A' B' C' ↔ reciprocal T'))
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  obtain ⟨d,p,l,td,tp,tl,dp,dl,diff,gap,sum,_⟩ := particle_third_balance w two three neg
  have rl := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dl
  obtain ⟨_,lin,quad,_⟩ := particle_four_atoms w kc lp two three four
  refine ⟨f,r,t,k,g,h,l,p,d,two,three,four,neg,opp,tl,tp,gap,td,dl,dp,diff,sum,
    particle_composition_obstruction w two diff,particle_primitive_basis w,lin,quad,
    sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  obtain ⟨m,bm,aa,_⟩ := particle_trace_phase w ph neg
  obtain ⟨n,an,bb,_⟩ := particle_trace_phase w (sixth_reverse w ph) neg
  obtain ⟨me,ne,dist,mm,nn,mn,roots⟩ := particle_center_roots w ph aa bb
  obtain ⟨s,ms⟩ := add m n
  have mg := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w bm an (sixth_reverse w ph).2.1 ms) neg)).mp ms
  exact ⟨ca,cb,z,bz,norm,graph,m,n,aa,bb,me,ne,dist,mm,nn,mn,roots,
    particle_rotation_frame w kc lp two three four neg opp ph bz norm tp tl rl gap roots td dp dl sum aa bb mg mm nn mn me ne dist⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCovariancePair
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t : X}
variable {F' G' A' B' T' : X → X → Prop}

/-- Moving the two labels back through one motion gives a complete
    pair again. Its square and mixed product are the pullbacks of
    the two quadratic measurements through that same motion. -/
theorem particle_covariance_pair (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kt : TableAction K T') (pair : PairResolution Q e o F' G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B') :
    ∃ U' V' C' D', PowerSpace Q e o K e U' ∧ PowerSpace Q e o K e V' ∧
      PowerSpace Q e o K r C' ∧ PowerSpace Q e o K r D' ∧
      SectionMove T' U' F' ∧ SectionMove T' V' G' ∧ SectionMove T' C' A' ∧ SectionMove T' D' B' ∧
      PairResolution Q e o U' V' ∧ SectionProduct Q e o U' U' C' ∧ SectionProduct Q e o U' V' D' := by
  obtain ⟨u,v,basis,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  obtain ⟨p,pu⟩ := kt.onto u
  obtain ⟨q,qv⟩ := kt.onto v
  obtain ⟨lin,_⟩ := hs_action_linear w kc lp (hs_action_reverse kt)
  have frame : PlaneFrame Q e o e p q := ⟨basis.1,
    lin (x:=u) (u:=p) (y:=u) (v:=p) pu pu basis.2.1,
    lin (x:=v) (u:=q) (y:=v) (v:=q) qv qv basis.2.2.1,
    lin (x:=u) (u:=p) (y:=v) (v:=q) pu qv basis.2.2.2⟩
  let U' := fun x a => ap_value Q e o x p a
  let V' := fun x a => ap_value Q e o x q a
  have uf : SectionMove T' U' F' := by
    intro x y xy z
    exact (particle_primitive_move w kc lp kt pu x y xy z).trans (first y z).symm
  have vg : SectionMove T' V' G' := by
    intro x y xy z
    exact (particle_primitive_move w kc lp kt qv x y xy z).trans (second y z).symm
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have lt := (hs_same_group sol _).2.mp kt
  have space := particle_power_space w kc lp r
  obtain ⟨C',pc,ca⟩ := particle_space_pull space kt lt pa
  obtain ⟨D',pd,db⟩ := particle_space_pull space kt lt pb
  refine ⟨U',V',C',D',
    (particle_primitive_label w kc two three).mpr ⟨p,fun _ _ => Iff.rfl⟩,
    (particle_primitive_label w kc two three).mpr ⟨q,fun _ _ => Iff.rfl⟩,
    pc,pd,uf,vg,(fun {_ _} xy z => ca _ _ z xy),(fun {_ _} xy z => db _ _ z xy),
    (particle_resolution_labels w kc lp).mpr ⟨p,q,frame,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩,?_,?_⟩
  · intro x a b c xa xb xc
    obtain ⟨y,xy⟩ := kt.total x
    exact ff y a b c ((uf xy a).mp xa) ((uf xy b).mp xb) ((ca x y c xy).mp xc)
  intro x a b c xa xb xc
  obtain ⟨y,xy⟩ := kt.total x
  exact fg y a b c ((uf xy a).mp xa) ((vg xy b).mp xb) ((db x y c xy).mp xc)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCovarianceChange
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

/-- Transport a point action through the whole graph, keeping
    agreement invariant under all representative changes. -/
theorem particle_covariance_change (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kt : TableAction K T') (kr : TableAction K R') :
    let change := fun (T' R' U' : X → X → Prop) =>
      ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)
    ∃ U', TableAction K U' ∧ TableAction L U' ∧ change T' R' U' ∧
      ∀ V', change T' R' V' → Equivalent V' U' := by
  intro change
  let U' := Chain (Chain T' R') (Reverse T')
  have ku := action_chain (action_chain kt kr) (hs_action_reverse kt)
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have atPoint : change T' R' U' := by
    intro x y u v xu yv
    constructor
    · rintro ⟨b,⟨a,xa,ab⟩,yb⟩
      obtain ⟨_,same,_⟩ := hs_action_linear w kc lp kt
      exact kr.respects ((hs_point_rows w kc lp a u).2.mp (same xa xu))
        ((hs_point_rows w kc lp b v).2.mp (same yb yv)) ab
    exact fun uv => ⟨v,⟨u,xu,uv⟩,yv⟩
  refine ⟨U',ku,(hs_same_group sol _).2.mp ku,atPoint,?_⟩
  intro V' move x y
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,yv⟩ := kt.total y
  exact (move x y u v xu yv).trans (atPoint x y u v xu yv).symm


/-- The complementary equation survives an arbitrary change of input. -/
theorem particle_covariance_sum (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (back : ∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v))
    (sum : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) :
    ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x := by
  intro x y z xy xz
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,yv⟩ := kt.total y
  obtain ⟨p,zp⟩ := kt.total z
  have s := sum u v p ((pass _ _ _ _ xu yv).mp xy) ((back _ _ _ _ xu zp).mp xz)
  exact (hs_action_linear w kc lp (hs_action_reverse kt)).2.2.1 yv zp xu s


/-- Reindexing both readings and the intervening motion preserves
    the entire section equation in both directions. -/
theorem particle_covariance_move (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') :
    SectionMove U' B' A' ↔ SectionMove R' I' H' := by
  constructor
  · intro mv u v uv z
    obtain ⟨x,xu⟩ := kt.onto u
    obtain ⟨y,yv⟩ := kt.onto v
    have xy := (pass _ _ _ _ xu yv).mpr uv
    exact (bi xu z).symm.trans ((mv xy z).trans (ah yv z))
  intro mv x y xy z
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,yv⟩ := kt.total y
  have uv := (pass _ _ _ _ xu yv).mp xy
  exact (bi xu z).trans ((mv uv z).trans (ah yv z).symm)


/-- The gain of an individual reading travels with the motion. -/
theorem particle_covariance_gain (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (ah : SectionMove T' A' H') (gain : MotionGain Q e o R' H' a) :
    MotionGain Q e o U' A' a := by
  intro x y i j xy xi yj
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,yv⟩ := kt.total y
  exact gain _ _ _ _ ((pass _ _ _ _ xu yv).mp xy) ((ah xu i).mp xi) ((ah yv j).mp yj)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCovarianceCensus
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

/-- Reindex the motion, its mate and the measured graph together.
    Both the joint numerator and the census survive in both directions. -/
theorem particle_covariance_census (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (back : ∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v))
    (ah : SectionMove T' A' H') (q : X) :
    CensusGain Q e o K U' V' A' q ↔ CensusGain Q e o K R' S' H' q := by
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have lt := (hs_same_group sol _).2.mp kt
  constructor
  · rintro ⟨j,m,c,h,⟨pa,tr⟩,count,mq⟩
    have ph := (particle_power_space w kc lp j).2.2.2 _ _ _ kt lt pa ah
    refine ⟨j,m,c,h,⟨ph,?_⟩,count,mq⟩
    intro u v l a b c d uv ul ua vb lc bc
    obtain ⟨x,xu⟩ := kt.onto u
    obtain ⟨y,yv⟩ := kt.onto v
    obtain ⟨z,zl⟩ := kt.onto l
    exact tr _ _ _ _ _ _ _ ((pass _ _ _ _ xu yv).mpr uv) ((back _ _ _ _ xu zl).mpr ul)
      ((ah xu a).mpr ua) ((ah yv b).mpr vb) ((ah zl c).mpr lc) bc
  rintro ⟨j,m,c,h,⟨ph,tr⟩,count,mq⟩
  have pa := (particle_power_space w kc lp j).2.2.2 _ _ A' (hs_action_reverse kt)
    (hs_action_reverse lt) ph (fun {_ _} xy z => (ah xy z).symm)
  refine ⟨j,m,c,h,⟨pa,?_⟩,count,mq⟩
  intro x y z a b c d xy xz xa yb zc bc
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,yv⟩ := kt.total y
  obtain ⟨l,zl⟩ := kt.total z
  exact tr _ _ _ _ _ _ _ ((pass _ _ _ _ xu yv).mp xy) ((back _ _ _ _ xu zl).mp xz)
    ((ah xu a).mp xa) ((ah yv b).mp yb) ((ah zl c).mp zc) bc

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCovarianceWeights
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

/-- The two admissible motions of the mixed graph and both measured
    ratios are recovered in the moved frame, with the same critical gains. -/
theorem particle_covariance_weights (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : SixthPair Q e o a b) (kt : TableAction K T')
    (pair : PairResolution Q e o F' G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (test : SplitMotion Q K B' R') (dual : SplitMotion Q K B' S')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (sq : ∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l)
    (mid : ∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p)
    (ku : TableAction K U') (kv : TableAction K V')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (back : ∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v))
    (add : ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) :
    ∃ W' Z' D' E', PairResolution Q e o W' Z' ∧
      PowerSpace Q e o K e W' ∧ PowerSpace Q e o K e Z' ∧
      PowerSpace Q e o K r D' ∧ PowerSpace Q e o K r E' ∧
      SectionMove T' W' F' ∧ SectionMove T' Z' G' ∧ SectionMove T' D' A' ∧ SectionMove T' E' B' ∧
      SectionProduct Q e o W' W' D' ∧ SectionProduct Q e o W' Z' E' ∧
      MotionGain Q e o U' W' a ∧ MotionGain Q e o U' Z' b ∧
      MotionGain Q e o V' W' b ∧ MotionGain Q e o V' Z' a ∧
      SplitMotion Q K E' U' ∧ SplitMotion Q K E' V' ∧ ¬ Equivalent U' V' ∧
      (∀ N', SplitMotion Q K E' N' → Equivalent N' U' ∨ Equivalent N' V') ∧
      (∀ q, CensusGain Q e o K U' V' D' q ↔ SameRow Q q l) ∧
      (∀ q, CensusGain Q e o K U' V' E' q ↔ SameRow Q q p) := by
  obtain ⟨W',Z',D',E',pw,pz,pd,pe,wf,zg,da,eb,resolve,ww,wz⟩ :=
    particle_covariance_pair w kc lp two three kt pair pa pb ff fg
  have wu := particle_covariance_gain kt pass wf fr
  have zu := particle_covariance_gain kt pass zg gr
  have wv := particle_covariance_gain kt back wf fs
  have zv := particle_covariance_gain kt back zg gs
  have fixU : SectionMove U' E' E' := (particle_covariance_move kt pass eb eb).mpr test.2.1
  have fixV : SectionMove V' E' E' := (particle_covariance_move kt back eb eb).mpr dual.2.1
  obtain ⟨X',Y',xs,ys,_,_,_,_,apart,wx,zx,wy,zy,only⟩ :=
    particle_factor_complete w kc lp two three resolve pe.1 wz ph
  have xu := particle_factor_unique w kc lp resolve xs.1 ku wx zx wu zu am_refl am_refl
  have yv := particle_factor_unique w kc lp resolve ys.1 kv wy zy wv zv am_refl am_refl
  refine ⟨W',Z',D',E',resolve,pw,pz,pd,pe,wf,zg,da,eb,ww,wz,wu,zu,wv,zv,
    ⟨ku,fixU,V',kv,add⟩,⟨kv,fixV,U',ku,fun x y z xy xz => an_swap w (add x z y xz xy)⟩,
    ?_,?_,fun q => (particle_covariance_census w kc lp kt pass back da q).trans (sq q),
    fun q => (particle_covariance_census w kc lp kt pass back eb q).trans (mid q)⟩
  · exact fun same => apart (fun x y => (xu x y).trans ((same x y).trans (yv x y).symm))
  intro N' split
  rcases only N' split with nx|ny
  · exact .inl (fun x y => (nx x y).trans (xu x y))
  exact .inr (fun x y => (ny x y).trans (yv x y))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCovarianceSign
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f g : X} {R' V' : X → X → Prop}

/-- Complementarity distinguishes the two signs of a motion.
    Both complements are inverse motions. At the unit their two sums
    would have to be opposite even though each returns the unit. -/
theorem particle_covariance_sign (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o) (kr : TableAction K R') (kv : TableAction K V')
    (opp : Equivalent V' (Chain R' (am_mul Q e o g)))
    (compR : ∃ S', TableAction K S' ∧ ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (compV : ∃ S', TableAction K S' ∧ ∀ x y z, V' x y → S' x z → IntrinsicSum Q y z x) :
    False := by
  obtain ⟨S',ks,rs⟩ := compR
  obtain ⟨W',kw,vw⟩ := compV
  obtain ⟨y,ey⟩ := kr.total e
  obtain ⟨u,ue⟩ := kr.onto e
  obtain ⟨v,ve⟩ := kv.onto e
  have rg := (an_axis w neg).1
  have ge := am_one_right w rg
  obtain ⟨z,gy,_⟩ := am_total w rg y
  have ez := (opp e z).mpr ⟨y,ey,gy⟩
  have ug := (opp u g).mpr ⟨e,ue,ge⟩
  have gu := (hs_action_linear w kc lp (hs_action_reverse kv)).2.2.2 ug ve (sign_unit w neg)
  have yu := rs e y u ey ((particle_factor_inverse w kc lp kr ks rs u e).mp ue)
  have zv := vw e z v ez ((particle_factor_inverse w kc lp kv kw vw v e).mp ve)
  exact an_distinct w neg ((an_group w).single zv (ag_distrib w yu gy gu ge))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCovarianceSelect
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

/-- Graph equivalence is reflected by a surjective change of input. -/
theorem particle_covariance_equal (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (back : ∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v)) :
    Equivalent U' V' ↔ Equivalent R' S' := by
  constructor
  · intro eq u v
    obtain ⟨x,xu⟩ := kt.onto u
    obtain ⟨y,yv⟩ := kt.onto v
    exact (pass _ _ _ _ xu yv).symm.trans ((eq x y).trans (back _ _ _ _ xu yv))
  intro eq x y
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,yv⟩ := kt.total y
  exact (pass _ _ _ _ xu yv).trans ((eq u v).trans (back _ _ _ _ xu yv).symm)


/-- A triple sees both signs. Requiring the complementary action
    selects exactly one, even after an arbitrary change of input. -/
theorem particle_covariance_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o) (kt : TableAction K T') (kr : TableAction K R') (ku : TableAction K U')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') (cj : SectionMove T' C' J')
    (lift : ∀ T' V', TableAction K T' → TableAction K V' →
      ((∀ x y z, T' x y → V' x z → ∀ t,
        (H' y t ↔ H' z t) ∧ (I' y t ↔ I' z t) ∧ (J' y t ↔ J' z t)) ↔
        Equivalent T' V' ∨ Equivalent V' (Chain T' (am_mul Q e o g))))
    (mate : ∃ V', TableAction K V' ∧ ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) :
    let follows := fun (R' H' I' J' : X → X → Prop) =>
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let hasMate := fun (U' : X → X → Prop) =>
      ∃ V', TableAction K V' ∧ ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x
    follows U' A' B' C' ∧
    (∀ D', TableAction K D' →
      (follows D' A' B' C' ↔ Equivalent D' U' ∨ Equivalent D' (Chain U' (am_mul Q e o g)))) ∧
    (∀ D', TableAction K D' → hasMate D' → follows D' A' B' C' → Equivalent D' U') ∧
    TableAction K (Chain U' (am_mul Q e o g)) ∧ TableAction L (Chain U' (am_mul Q e o g)) ∧
    ¬ Equivalent U' (Chain U' (am_mul Q e o g)) ∧
    follows (Chain U' (am_mul Q e o g)) A' B' C' ∧
    ¬ hasMate (Chain U' (am_mul Q e o g)) := by
  intro follows hasMate
  have minus : ∀ x y u v, T' x u → T' y v →
      (Chain U' (am_mul Q e o g) x y ↔ Chain R' (am_mul Q e o g) u v) := by
    intro x y u v xu yv
    constructor
    · rintro ⟨p,xp,py⟩
      obtain ⟨q,pq⟩ := kt.total p
      exact ⟨q,(pass _ _ _ _ xu pq).mp xp,(hs_action_linear w kc lp kt).2.2.2 pq yv py⟩
    rintro ⟨q,uq,qv⟩
    obtain ⟨p,pq⟩ := kt.onto q
    exact ⟨p,(pass _ _ _ _ xu pq).mpr uq,
      (hs_action_linear w kc lp (hs_action_reverse kt)).2.2.2 pq yv qv⟩
  have choices : ∀ D', TableAction K D' →
      (follows D' A' B' C' ↔ Equivalent D' U' ∨ Equivalent D' (Chain U' (am_mul Q e o g))) := by
    intro D' kd
    obtain ⟨Z',kz,_,orig,_⟩ := particle_covariance_change w kc lp (hs_action_reverse kt) kd
    have re : ∀ x y u v, T' x u → T' y v → (D' x y ↔ Z' u v) :=
      fun x y u v xu yv => (orig u v x y xu yv).symm
    have a := particle_covariance_move kt re ah bi
    have b := particle_covariance_move kt re bi cj
    have c := particle_covariance_move kt re cj ah
    have same := lift _ _ kr kz
    have eq := particle_covariance_equal kt re pass
    have opp := particle_covariance_equal kt re minus
    constructor
    · rintro ⟨da,db,dc⟩
      have step := same.mp (fun _ _ _ xy xz t =>
        ⟨(ih xy t).symm.trans (a.mp da xz t),(ji xy t).symm.trans (b.mp db xz t),
         (hj xy t).symm.trans (c.mp dc xz t)⟩)
      rcases step with pos|no
      · exact .inl (eq.mpr (fun x y => (pos x y).symm))
      exact .inr (opp.mpr no)
    intro option
    have signs : Equivalent R' Z' ∨ Equivalent Z' (Chain R' (am_mul Q e o g)) := by
      rcases option with pos|no
      · exact .inl (fun x y => (eq.mp pos x y).symm)
      exact .inr (opp.mp no)
    have agree := same.mpr signs
    refine ⟨a.mpr ?_,b.mpr ?_,c.mpr ?_⟩
    · intro x z xz t
      obtain ⟨y,xy⟩ := kr.total x
      exact (ih xy t).trans (agree x y z xy xz t).1
    · intro x z xz t
      obtain ⟨y,xy⟩ := kr.total x
      exact (ji xy t).trans (agree x y z xy xz t).2.1
    intro x z xz t
    obtain ⟨y,xy⟩ := kr.total x
    exact (hj xy t).trans (agree x y z xy xz t).2.2
  obtain ⟨ko,lo,apart⟩ := particle_rotation_opposite w kc lp neg ku
  refine ⟨(choices _ ku).mpr (.inl (fun _ _ => Iff.rfl)),choices,?_,ko,lo,apart,
    (choices _ ko).mpr (.inr (fun _ _ => Iff.rfl)),?_⟩
  · intro D' kd comp followsD
    rcases (choices _ kd).mp followsD with yes|no
    · exact yes
    exact False.elim (particle_covariance_sign w kc lp neg ku kd no mate comp)
  exact particle_covariance_sign w kc lp neg ku ko (fun _ _ => Iff.rfl) mate

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCovarianceShift
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b i j k r t Z : X}
variable {F' G' H' R' S' : X → X → Prop}

/-- On an exact graph the critical gap cancels its mixed coefficient.
    The two orders of applying the cycle and the area map therefore
    differ by the original input at every point. -/
theorem particle_covariance_shift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (phaseGap : IntrinsicSum Q b Z a) (kr : TableAction K R')
    (ph : PowerSpace Q e o K r H')
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (ri : Aligned Q e i) (rk : Aligned Q e k) (jz : am_mul Q e o j Z e) :
    ∀ x y u v p, S' x y → AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
      R' u p → IntrinsicSum Q v x p := by
  have zj := am_reverse w jz
  have rz := ad_axis w zj
  obtain ⟨I,zi,_⟩ := am_total w rz i
  obtain ⟨N,zk,_⟩ := am_total w rz k
  have normalized : PlaneFit Q e o (SectionScale Q e o Z H') (BlockTwo Q e o f) I e N o := by
    intro x A B C D block
    obtain ⟨d,xd,read⟩ := fit x A B C D block
    obtain ⟨l,zd,_⟩ := am_total w rz d
    exact ⟨l,⟨d,xd,zd⟩,particle_blend_scale w read zi zj zk (am_zero_right w rz) zd⟩
  have power := (particle_power_space w kc lp r).2.1.1 Z H' rz ph
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,ii⟩ := add I I
  obtain ⟨_,nn⟩ := add N N
  intro x y u v p xy xu yv up
  obtain ⟨U,zu,_⟩ := am_total w rz u
  obtain ⟨V,zv,_⟩ := am_total w rz v
  obtain ⟨q,zx,_⟩ := am_total w rz x
  obtain ⟨d,ud⟩ := kr.total U
  have zp := (hs_action_linear w kc lp kr).2.2.2 up ud zu
  have scaled := particle_closure_shift w kc two three first second fr gr fs gs phaseGap
    power (am_closed w zi ri) (am_closed w zk rk) normalized ii nn x y U V d q xy
    (particle_closure_scale w xu zu) (particle_closure_scale w yv zv) ud zx
  exact ag_distrib w scaled (particle_reassociate w jz zv am_one_left)
    (particle_reassociate w jz zx am_one_left) (particle_reassociate w jz zp am_one_left)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCovarianceFormula
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f : X}
variable {R' U' V' W' : X → X → Prop}

/-- Evaluating R(U + V) = U + Id at Ux and Vx cancels the two
    opposite mixed products. The resulting formula for twice Rx
    uses only the sums in the original table. -/
theorem particle_covariance_formula (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kr : TableAction K R') (ku : TableAction K U')
    (kv : TableAction K V') (kw : TableAction K W')
    (sqU : ∀ x y z, U' x y → U' y z → IntrinsicSum Q x z o)
    (sqV : ∀ x y z, V' x y → V' y z → IntrinsicSum Q x z o)
    (prod : ∀ x v h, V' x v → U' v h → W' x h)
    (anti : ∀ x u v p q, U' x u → V' x v → V' u p → U' v q → IntrinsicSum Q p q o)
    (law : ∀ x u v p q y, U' x u → V' x v → R' u p → R' v q →
      IntrinsicSum Q p q y → IntrinsicSum Q u x y) :
    ∀ x y u v h, R' x y → U' x u → V' x v → W' x h →
      ∃ p q d, IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
        IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x := by
  intro x y u v h xy xu xv xh
  obtain ⟨t,ut⟩ := ku.total u
  obtain ⟨k,uk⟩ := kv.total u
  obtain ⟨l,vl⟩ := kv.total v
  obtain ⟨m,vm⟩ := ku.total v
  have xt := sqU _ _ _ xu ut
  have lt := an_unique w (sqV _ _ _ xv vl) xt
  have vt := kv.respects am_refl ((hs_point_rows w kc lp l t).2.mp lt) vl
  have mh := (hs_action_linear w kc lp kw).2.1 (prod _ _ _ xv vm) xh
  have vh := ku.respects am_refl ((hs_point_rows w kc lp m h).2.mp mh) vm
  have kh := anti _ _ _ _ _ xu xv uk vh
  obtain ⟨a,ta⟩ := kr.total t
  obtain ⟨b,kb⟩ := kr.total k
  obtain ⟨c,hc⟩ := kr.total h
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨_,_,_,linear⟩ := hs_action_linear w kc lp kr
  have ya := (an_left w neg).mp (linear xy ta (sign_mul w neg xt))
  have bc := (an_left w neg).mp (linear kb hc (sign_mul w neg kh))
  have add := (an_group w).reversible.toProbeSum.total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨r,ab⟩ := add a b
  obtain ⟨s,ca⟩ := add c a
  have tu := law u t k a b r ut uk ta kb ab
  have hv := law v h t c a s vh vt hc ta ca
  obtain ⟨p,yy⟩ := add y y
  obtain ⟨D,aa⟩ := add a a
  have pD := raq_neg_add w ya ya yy aa
  have rs := raq_medial w aa bc ab (an_swap w ca) (zero D).2
  obtain ⟨q,uv⟩ := add u v
  obtain ⟨d,qh⟩ := add q h
  obtain ⟨i,th⟩ := add t h
  have iq := raq_medial w tu hv th uv rs
  have td := az_rotate w th (an_swap w qh) iq
  have dx := ro_back w (an_swap w td) (an_swap w xt)
  exact ⟨p,q,d,yy,uv,qh,az_rotate w pD dx (zero x).1⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCovarianceCompute
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b i j k r t Z : X}
variable {F' G' H' I' J' R' S' : X → X → Prop}

/-- The transported area map gives RV = UR. Adding this to
    RU = US + Id and using R + S = Id gives R(U + V) = U + Id.
    Hence twice the motion is determined by the three area outputs. -/
theorem particle_covariance_compute (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (phaseGap : IntrinsicSum Q b Z a) (kr : TableAction K R') (ks : TableAction K S')
    (inv : ∀ u v, R' u v ↔ S' v u)
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J') (ih : SectionMove R' I' H')
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (ri : Aligned Q e i) (rk : Aligned Q e k) (jz : am_mul Q e o j Z e) :
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    read H' I' J' → read I' J' H' → read J' H' I' →
    (∀ x y z, AreaOutput Q e o f H' x y → AreaOutput Q e o f H' y z → IntrinsicSum Q x z o) →
    (∀ x y z, AreaOutput Q e o f I' x y → AreaOutput Q e o f I' y z → IntrinsicSum Q x z o) →
    (∀ x y u v a, R' x u → R' y v → wa Q e f o x y a → wa Q e f o u v a) →
    ∀ x y u v h, R' x y → AreaOutput Q e o f H' x u → AreaOutput Q e o f I' x v →
      AreaOutput Q e o f J' x h →
      ∃ p q d, IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
        IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x := by
  intro read hit hi hj sqU sqV areaR
  have anti := particle_closure_symmetry w kc two three ph pi pj hit.2
  have shift := particle_covariance_shift w kc lp two three first second fr gr fs gs
    phaseGap kr ph fit ri rk jz
  refine particle_covariance_formula w kc lp kr hit.1 hi.1 hj.1 sqU sqV hit.2 anti ?_
  intro x u v p q y xu xv up vq pq
  obtain ⟨b,xb⟩ := kr.total x
  obtain ⟨c,xc⟩ := ks.total x
  obtain ⟨d,cd,_⟩ := particle_area_total w kc two three ph c
  have bq := particle_closure_move w kc lp kr ks inv areaR ih xb vq xv
  have qd := (hs_action_linear w kc lp hit.1).2.2.1 bq cd xu (back x b c xb xc)
  have dx := shift x c u d p xc xu cd up
  obtain ⟨l,ux⟩ := (an_group w).reversible.toProbeSum.total u x
  have yl := (an_group w).single (an_swap w pq) (az_rotate w qd dx ux)
  exact (ag_rows w am_refl am_refl (am_rev yl)).mp ux

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCovarianceRecover
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t : X}
variable {T' R' U' A' B' C' H' I' J' : X → X → Prop}

/-- The three transported area outputs determine the entire graph
    of the motion. For the converse compare both candidate outputs
    using the very same three readings and cancel the doubling. -/
theorem particle_covariance_recover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kt : TableAction K T') (ku : TableAction K U')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (areaT : ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a)
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (pc : PowerSpace Q e o K r C')
    (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') (cj : SectionMove T' C' J')
    (formula : ∀ x y u v h, R' x y → AreaOutput Q e o f H' x u →
      AreaOutput Q e o f I' x v → AreaOutput Q e o f J' x h →
      ∃ p q d, IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
        IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x) :
    ∀ x y, U' x y ↔ ∃ u v h p q d, AreaOutput Q e o f A' x u ∧
      AreaOutput Q e o f B' x v ∧ AreaOutput Q e o f C' x h ∧
      IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
      IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x := by
  intro x y
  have carry : ∀ z u v h, U' x z → AreaOutput Q e o f A' x u →
      AreaOutput Q e o f B' x v → AreaOutput Q e o f C' x h →
      ∃ p q d, IntrinsicSum Q z z p ∧ IntrinsicSum Q u v q ∧
        IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x := by
    intro z u v h xz xu xv xh
    obtain ⟨a,xa⟩ := kt.total x
    obtain ⟨b,zb⟩ := kt.total z
    obtain ⟨i,ui⟩ := kt.total u
    obtain ⟨j,vj⟩ := kt.total v
    obtain ⟨k,hk⟩ := kt.total h
    have rev := hs_action_reverse kt
    have inv : ∀ x y, T' x y ↔ Reverse T' y x := fun _ _ => Iff.rfl
    obtain ⟨l,m,n,bb,ij,mk,ln⟩ := formula a b i j k ((pass x z a b xa zb).mp xz)
      (particle_closure_move w kc lp kt rev inv areaT ah xa ui xu)
      (particle_closure_move w kc lp kt rev inv areaT bi xa vj xv)
      (particle_closure_move w kc lp kt rev inv areaT cj xa hk xh)
    obtain ⟨p,pl⟩ := kt.onto l
    obtain ⟨q,qm⟩ := kt.onto m
    obtain ⟨d,dn⟩ := kt.onto n
    obtain ⟨_,_,add,_⟩ := hs_action_linear w kc lp rev
    exact ⟨p,q,d,add zb zb pl bb,add ui vj qm ij,add qm hk dn mk,add pl dn xa ln⟩
  constructor
  · intro xy
    obtain ⟨u,xu,_⟩ := particle_area_total w kc two three pa x
    obtain ⟨v,xv,_⟩ := particle_area_total w kc two three pb x
    obtain ⟨h,xh,_⟩ := particle_area_total w kc two three pc x
    obtain ⟨p,q,d,sums⟩ := carry y u v h xy xu xv xh
    exact ⟨u,v,h,p,q,d,xu,xv,xh,sums⟩
  rintro ⟨u,v,h,p,q,d,xu,xv,xh,yy,uv,qh,pd⟩
  obtain ⟨z,xz⟩ := ku.total x
  obtain ⟨i,j,k,zz,uv',jh,ik⟩ := carry z u v h xz xu xv xh
  have law := an_group w
  have jq := law.single uv' uv
  have kd := law.single ((ag_rows w jq am_refl am_refl).mp jh) qh
  have ip := law.cancel (an_swap w ((ag_rows w am_refl kd am_refl).mp ik))
    (an_swap w pd) am_refl
  have zy := ri_half_unique w zz yy ip
  exact ku.respects am_refl ((hs_point_rows w kc lp z y).2.mp zy) xz

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCovarianceNecessary
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t x y z : X}
variable {T' R' S' U' A' B' C' H' I' J' : X → X → Prop}

/-- The sum of the three area outputs is the difference between
    the complementary images. One distinct pair makes this sum
    nonzero. Preserving the formula then forces unit area gain. -/
theorem particle_covariance_necessary (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') (cj : SectionMove T' C' J')
    (formula : ∀ x y u v h, R' x y → AreaOutput Q e o f H' x u →
      AreaOutput Q e o f I' x v → AreaOutput Q e o f J' x h →
      ∃ p q d, IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
        IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x)
    (xy : R' x y) (xz : S' x z)
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (different : ¬ SameRow Q y z)
    (point : ∀ x y, U' x y ↔ ∃ u v h p q d, AreaOutput Q e o f A' x u ∧
      AreaOutput Q e o f B' x v ∧ AreaOutput Q e o f C' x h ∧
      IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
      IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x) :
    ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a := by
  obtain ⟨i,ix⟩ := kt.onto x
  obtain ⟨j,jy⟩ := kt.onto y
  obtain ⟨a,b,c,p,q,s,ia,ib,ic,jj,ab,qc,ps⟩ :=
    (point i j).mp ((pass i j x y ix jy).mpr xy)
  obtain ⟨u,xu,_⟩ := particle_area_total w kc two three ph x
  obtain ⟨v,xv,_⟩ := particle_area_total w kc two three pi x
  obtain ⟨h,xh,_⟩ := particle_area_total w kc two three pj x
  obtain ⟨l,m,n,yy,uv,mh,ln⟩ := formula x y u v h xy xu xv xh
  have law := an_group w
  have live : ¬ SameRow Q n o := by
    intro no
    have lo := (ag_rows w am_refl no am_refl).mp ln
    have lx := law.single (law.reversible.toProbeSum.zero (ra_origin w) l).2 lo
    exact different (law.cancel yy (back x y z xy xz) lx)
  obtain ⟨d,_,⟨g,_,dg⟩,_,det⟩ := particle_alternating_area w kc lp kt
  have rd := ad_axis w dg
  have scaled : ∀ F' G' : X → X → Prop, PowerSpace Q e o K r G' →
      SectionMove T' F' G' → ∀ a u, AreaOutput Q e o f F' i a →
      AreaOutput Q e o f G' x u → ∃ A, T' a A ∧ am_mul Q e o d u A := by
    intro F' G' pg fg a u ia xu
    obtain ⟨A,aA⟩ := kt.total a
    obtain ⟨k,du,_⟩ := am_total w rd u
    have ps := (particle_power_space w kc lp r).2.1.1 d G' rd pg
    have kA := particle_area_unique w kc two three ps (particle_closure_scale w xu du)
      (particle_rotation_transport w kc lp kt rd det fg ix aA ia)
    exact ⟨A,aA,am_move w du am_refl am_refl kA⟩
  obtain ⟨A,aA,du⟩ := scaled A' H' ph ah a u ia xu
  obtain ⟨B,bB,dv⟩ := scaled B' I' pi bi b v ib xv
  obtain ⟨C,cC,dh⟩ := scaled C' J' pj cj c h ic xh
  obtain ⟨Y,pY⟩ := kt.total p
  obtain ⟨V,qV⟩ := kt.total q
  obtain ⟨N,sN⟩ := kt.total s
  obtain ⟨_,_,add,_⟩ := hs_action_linear w kc lp kt
  have lY := law.single yy (add jy jy pY jj)
  have nN := law.cancel ln ((ag_rows w lY am_refl am_refl).mpr (add pY sN ix ps)) am_refl
  obtain ⟨U,dm,_⟩ := am_total w rd m
  have UV := law.single (ag_distrib w uv du dv dm) (add aA bB qV ab)
  obtain ⟨k,dn,_⟩ := am_total w rd n
  have kN := law.single ((ag_rows w UV am_refl am_refl).mp (ag_distrib w mh dm dh dn))
    (add qV cC sN qc)
  have de := particle_action_cancel w live (am_move w dn am_refl am_refl
    (am_trans kN (am_rev nN))) am_one_left
  intro i j a b c ia jb ij
  exact det i j a b c c ia jb ij (am_move w am_one_left (am_rev de) am_refl am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCovarianceFrame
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

/-- Work at one recovered unit, then move every input together.
    Recover the complementary cycle from its three area outputs
    wherever the ordered product survives. -/
theorem particle_covariance_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (phaseGap : IntrinsicSum Q b Z a) (norm : NormAt Q e o Z t) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (td : am_mul Q e o t d e) (dp : IntrinsicSum Q d p e) (dl' : IntrinsicSum Q d l o)
    (sum : ∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mn : IntrinsicSum Q m n g) (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m)
    (prod : am_mul Q e o m n e) (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n) :
    ∃ x y z F' G' A' B' R' S',
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
      (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
      (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
      R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
      MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
      BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
      (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
      (∃ Φ, ProductReading Q e o K L Φ ∧
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
        (∀ Φ, ProductReading Q e o K L Φ →
          (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
          (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
          (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
          (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
      (∀ H', PowerSpace Q e o K r H' →
        (Coupling Q e o t K (OuterReading Q e o F' H') ∧
          ∀ y, AxisWeight Q e o K L o (fun x z => OuterReading Q e o F' H' x y z)) ∧
        Equivalent (OuterReading Q e o F' H' x) H') ∧
      (∀ H', PowerSpace Q e o K r H' →
        (Coupling Q e o t K (OuterReading Q e o G' H') ∧
          ∀ y, AxisWeight Q e o K L e (fun x z => OuterReading Q e o G' H' x y z)) ∧
        Equivalent (OuterReading Q e o G' H' x) H') ∧
      let cycle := fun (H' I' J' : X → X → Prop) =>
        PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
        SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
      let read := fun (H' I' J' : X → X → Prop) =>
        TableAction K (AreaOutput Q e o f H') ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
      let change := fun (T' R' U' : X → X → Prop) =>
        ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)
      let follows := fun (R' H' I' J' : X → X → Prop) =>
        SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
      let hasMate := fun (U' : X → X → Prop) =>
        ∃ V', TableAction K V' ∧ ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x
      let area := fun (T' : X → X → Prop) =>
        ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a
      let diagonal := fun (T' : X → X → Prop) =>
        ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
          MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
      let pulled := fun (T' H' I' J' A' B' C' : X → X → Prop) =>
        PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
        SectionMove T' A' H' ∧ SectionMove T' B' I' ∧ SectionMove T' C' J'
      (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
        ¬ SameRow Q i k) ∧
      (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
        ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
        am_mul Q e o j Z e ∧ am_star Q e o i k ∧
        (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) ∧
      (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
        ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
          ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
            Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') ∧
      area R' ∧
      (∃ T₀, TableAction K T₀ ∧ area T₀ ∧ ¬ diagonal T₀) ∧
      ∀ T', TableAction K T' →
      ∃ U' V', TableAction K U' ∧ TableAction L U' ∧ TableAction K V' ∧ TableAction L V' ∧
        change T' R' U' ∧ change T' S' V' ∧
        (∀ N', change T' R' N' → Equivalent N' U') ∧
        (∀ N', change T' S' N' → Equivalent N' V') ∧
        (∀ u v, U' u v ↔ V' v u) ∧
        (∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) ∧
        (Equivalent U' R' ↔ diagonal T') ∧
        (∃ W' Z' D' E', PairResolution Q e o W' Z' ∧
          PowerSpace Q e o K e W' ∧ PowerSpace Q e o K e Z' ∧
          PowerSpace Q e o K r D' ∧ PowerSpace Q e o K r E' ∧
          SectionMove T' W' F' ∧ SectionMove T' Z' G' ∧ SectionMove T' D' A' ∧ SectionMove T' E' B' ∧
          SectionProduct Q e o W' W' D' ∧ SectionProduct Q e o W' Z' E' ∧
          MotionGain Q e o U' W' a ∧ MotionGain Q e o U' Z' b ∧
          MotionGain Q e o V' W' b ∧ MotionGain Q e o V' Z' a ∧
          SplitMotion Q K E' U' ∧ SplitMotion Q K E' V' ∧ ¬ Equivalent U' V' ∧
          (∀ N', SplitMotion Q K E' N' → Equivalent N' U' ∨ Equivalent N' V') ∧
          (∀ q, CensusGain Q e o K U' V' D' q ↔ SameRow Q q l) ∧
          (∀ q, CensusGain Q e o K U' V' E' q ↔ SameRow Q q p)) ∧
        ∀ H' I' J', cycle H' I' J' → read H' I' J' →
          (∀ x y u v h, R' x y → AreaOutput Q e o f H' x u →
            AreaOutput Q e o f I' x v → AreaOutput Q e o f J' x h →
            ∃ p q d, IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
              IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x) ∧
          (∃ A' B' C', pulled T' H' I' J' A' B' C') ∧
          ∀ A' B' C', pulled T' H' I' J' A' B' C' →
            follows U' A' B' C' ∧
            (∀ D', TableAction K D' →
              (follows D' A' B' C' ↔ Equivalent D' U' ∨ Equivalent D' (Chain U' (am_mul Q e o g)))) ∧
            (∀ D', TableAction K D' → hasMate D' → follows D' A' B' C' → Equivalent D' U') ∧
            TableAction K (Chain U' (am_mul Q e o g)) ∧ TableAction L (Chain U' (am_mul Q e o g)) ∧
            ¬ Equivalent U' (Chain U' (am_mul Q e o g)) ∧
            follows (Chain U' (am_mul Q e o g)) A' B' C' ∧
            ¬ hasMate (Chain U' (am_mul Q e o g)) ∧
            ((∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
              AreaOutput Q e o f C' x p) ↔ area T') ∧
            (area T' → read A' B' C' ∧ read B' C' A' ∧ read C' A' B') ∧
            ((∀ x y, U' x y ↔ ∃ u v h p q d, AreaOutput Q e o f A' x u ∧
                AreaOutput Q e o f B' x v ∧ AreaOutput Q e o f C' x h ∧
                IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
                IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x) ↔ area T') := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,low,high,
    witness,equation,image,rotate,_,_,_,general,areaR,force⟩ :=
    particle_rotation_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' sum aa bb mn mm nn prod me ne diff
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,low,high,?_⟩
  intro cycle read change follows hasMate area diagonal pulled
  obtain ⟨H₀,I₀,J₀,i₀,k₀,start,exact₀,values₀⟩ := witness
  obtain ⟨_,one₀,_,_,_,example₀,_,lift₀,decision₀⟩ := force H₀ I₀ J₀ start exact₀
  refine ⟨⟨H₀,I₀,J₀,i₀,k₀,start,exact₀,values₀⟩,equation,image,areaR,?_,?_⟩
  · obtain ⟨A₀,B₀,C₀,⟨u,v,h,ah,bi,cj⟩,_,_,_,fails⟩ := example₀
    exact ⟨_,exact₀.1,one₀.2.1,fun diag =>
      fails ((decision₀ _ exact₀.1 _ _ _ u v h ah bi cj).2.2.1.mpr diag)⟩
  intro T' kt
  obtain ⟨U',ku,lu,pass,unique⟩ := particle_covariance_change w kc lp kt test.1
  obtain ⟨V',kv,lv,other,uniqueV⟩ := particle_covariance_change w kc lp kt dual.1
  have add := particle_covariance_sum w kc lp kt pass other back
  have mate : hasMate U' := ⟨V',kv,add⟩
  have pull := (general _ kt).1
  refine ⟨U',V',ku,lu,kv,lv,pass,other,unique,uniqueV,
    particle_factor_inverse w kc lp ku kv add,add,?_,
    particle_covariance_weights w kc lp two three ph kt pair pa pb ff fg test dual
      fr gr fs gs sq mid ku kv pass other add,?_⟩
  · obtain ⟨pu,pv,pw,ih,ji,hj⟩ := start
    obtain ⟨A₀,qa,ah⟩ := pull _ pu
    obtain ⟨B₀,qb,bi⟩ := pull _ pv
    obtain ⟨C₀,qc,cj⟩ := pull _ pw
    have diag := (decision₀ _ kt _ _ _ qa qb qc ah bi cj).2.2.1
    obtain ⟨⟨ua,ub,uc⟩,_,selectU,_⟩ := particle_covariance_select w kc lp neg kt
      test.1 ku pass ih ji hj ah bi cj lift₀ mate
    constructor
    · intro same
      exact diag.mp ⟨qa,qb,qc,(fun {x y} xy => ua ((same x y).mpr xy)),
        (fun {x y} xy => ub ((same x y).mpr xy)),(fun {x y} xy => uc ((same x y).mpr xy))⟩
    intro diagonalT
    obtain ⟨_,_,_,ra,rb,rc⟩ := diag.mpr diagonalT
    have ru := selectU _ test.1 test.2.2 ⟨ra,rb,rc⟩
    exact fun x y => (ru x y).symm
  intro H' I' J' orbit hit
  obtain ⟨_,one,next,_,_,_,_,lift,decision⟩ := force H' I' J' orbit hit
  obtain ⟨hi,hj,_,_,_⟩ := rotate H' I' J' orbit hit
  obtain ⟨i,j,k,ei,fk,mean,jz,_⟩ := (equation _ _ _ orbit).mp hit
  obtain ⟨pu,pv,pw,ih,ji,jh⟩ := orbit
  have mixed := particle_cyclic_mixed w two three neg mn row left right
    (particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz).1
  have fit := particle_shared_fit w kc two three mixed pu ei fk mean
  have formula := particle_covariance_compute w kc lp two three first second fr gr fs gs
    phaseGap test.1 dual.1 inv back pu pv pw ih fit (particle_section_aligned w kc pu.1 ei)
    (particle_section_aligned w kc pu.1 fk) jz hit hi hj one.1 next.1 areaR
  refine ⟨formula,?_,?_⟩
  · obtain ⟨A₀,qa,ah⟩ := pull _ pu
    obtain ⟨B₀,qb,bi⟩ := pull _ pv
    obtain ⟨C₀,qc,cj⟩ := pull _ pw
    exact ⟨_,_,_,qa,qb,qc,ah,bi,cj⟩
  rintro A₀ B₀ C₀ ⟨qa,qb,qc,ah,bi,cj⟩
  obtain ⟨moves,both,selected,ko,lo,apart,also,no⟩ :=
    particle_covariance_select w kc lp neg kt test.1 ku pass ih ji jh ah bi cj lift mate
  obtain ⟨iffArea,carry,_⟩ := decision _ kt _ _ _ qa qb qc ah bi cj
  refine ⟨moves,both,selected,ko,lo,apart,also,no,iffArea,?_,⟨?_,?_⟩⟩
  · intro areaT
    obtain ⟨ab,bc,ca,_⟩ := carry areaT
    exact ⟨ab,bc,ca⟩
  · have different : ¬ SameRow Q y z := by
      intro yz
      have sy := dual.1.respects am_refl ((hs_point_rows w kc lp z y).2.mp (am_rev yz)) xz
      obtain ⟨i,yi,_⟩ := ap_total w y e
      have fy := (first y i).mpr yi
      have ai := fr _ _ _ _ xy hf.2.2 fy
      have bi := fs _ _ _ _ sy hf.2.2 fy
      have av := am_congr w (am_one_right w (ad_axis w ai)) ai am_refl am_refl
      have bv := am_congr w bi (am_one_right w ph.1) am_refl am_refl
      exact (particle_factor_six w ph).2.2.2.1 (am_trans av bv)
    exact particle_covariance_necessary w kc lp two three kt pass pu pv pw ah bi cj
      formula xy xz back different
  intro areaT
  exact particle_covariance_recover w kc lp two three kt ku pass areaT
    qa qb qc ah bi cj formula

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleCovarianceReturn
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

/-- Recovering the cycle and both ratios from the locked input. -/
theorem particle_covariance_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ f r t k g h l p d, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ IntrinsicSum Q t e k ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      am_mul Q e o t l g ∧ am_mul Q e o t p r ∧ IntrinsicSum Q e l p ∧
      am_mul Q e o t d e ∧ IntrinsicSum Q d l o ∧ IntrinsicSum Q d p e ∧
      ¬ SameRow Q p l ∧ (∃ c, IntrinsicSum Q l l c ∧ IntrinsicSum Q p c o) ∧
      (¬ ∃ a b, IntrinsicSum Q a a l ∧ IntrinsicSum Q a b p ∧ IntrinsicSum Q b b l) ∧
      PlaneFrame Q e o e e f ∧
      SharedAtom Q e o K L (PowerSpace Q e o K e) ∧ SharedAtom Q e o K L (PowerSpace Q e o K r) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        Critical Q e o a ∧ Critical Q e o b ∧
        ∃ Z, IntrinsicSum Q b Z a ∧ NormAt Q e o Z t ∧
          (∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L Z I F R) ∧
        ∃ m n, am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
        ¬ SameRow Q m e ∧ ¬ SameRow Q n e ∧ ¬ SameRow Q m n ∧
        am_mul Q e o m m n ∧ am_mul Q e o n n m ∧ am_mul Q e o m n e ∧
        (∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n) ∧
        ∃ x y z F' G' A' B' R' S',
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
          (PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e) ∧
          (PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e) ∧
          PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
          SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧ TableAction L R' ∧ TableAction L S' ∧
          (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
          R' x y ∧ S' x z ∧ (∀ u v, R' u v ↔ S' v u) ∧
          MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
          MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
          BlockTwo Q e o f x e e e o ∧ BlockTwo Q e o f y m e n o ∧ BlockTwo Q e o f z n e m o ∧
          (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
          (∀ q, CensusGain Q e o K R' S' A' q ↔ SameRow Q q l) ∧
          (∀ q, CensusGain Q e o K R' S' B' q ↔ SameRow Q q p) ∧
          (∃ Φ, ProductReading Q e o K L Φ ∧
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) ∧
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z)) ∧
            (∀ Φ, ProductReading Q e o K L Φ →
              (∀ z, Φ e o z ↔ CensusGain Q e o K R' S' A' z) →
              (∀ z, Φ e e z ↔ CensusGain Q e o K R' S' B' z) →
              (∀ z, Φ e o z ↔ SameRow Q z l) ∧ (∀ z, Φ e e z ↔ SameRow Q z p) ∧
              (∀ z, Φ t e z ↔ SameRow Q z o) ∧ (∀ z, Φ t r z ↔ SameRow Q z e)) ∧
          (∀ H', PowerSpace Q e o K r H' →
            (Coupling Q e o t K (OuterReading Q e o F' H') ∧
              ∀ y, AxisWeight Q e o K L o (fun x z => OuterReading Q e o F' H' x y z)) ∧
            Equivalent (OuterReading Q e o F' H' x) H') ∧
          (∀ H', PowerSpace Q e o K r H' →
            (Coupling Q e o t K (OuterReading Q e o G' H') ∧
              ∀ y, AxisWeight Q e o K L e (fun x z => OuterReading Q e o G' H' x y z)) ∧
            Equivalent (OuterReading Q e o G' H' x) H') ∧
          let cycle := fun (H' I' J' : X → X → Prop) =>
            PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
            SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
          let read := fun (H' I' J' : X → X → Prop) =>
            TableAction K (AreaOutput Q e o f H') ∧
            ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
          let change := fun (T' R' U' : X → X → Prop) =>
            ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)
          let follows := fun (R' H' I' J' : X → X → Prop) =>
            SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
          let hasMate := fun (U' : X → X → Prop) =>
            ∃ V', TableAction K V' ∧ ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x
          let area := fun (T' : X → X → Prop) =>
            ∀ x y u v a, T' x u → T' y v → wa Q e f o x y a → wa Q e f o u v a
          let diagonal := fun (T' : X → X → Prop) =>
            ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
              MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
          let pulled := fun (T' H' I' J' A' B' C' : X → X → Prop) =>
            PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
            SectionMove T' A' H' ∧ SectionMove T' B' I' ∧ SectionMove T' C' J'
          (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
            ¬ SameRow Q i k) ∧
          (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
            ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
            am_mul Q e o j Z e ∧ am_star Q e o i k ∧
            (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) ∧
          (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
            ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
              ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
                Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') ∧
          area R' ∧
          (∃ T₀, TableAction K T₀ ∧ area T₀ ∧ ¬ diagonal T₀) ∧
          ∀ T', TableAction K T' →
          ∃ U' V', TableAction K U' ∧ TableAction L U' ∧ TableAction K V' ∧ TableAction L V' ∧
            change T' R' U' ∧ change T' S' V' ∧
            (∀ N', change T' R' N' → Equivalent N' U') ∧
            (∀ N', change T' S' N' → Equivalent N' V') ∧
            (∀ u v, U' u v ↔ V' v u) ∧
            (∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) ∧
            (Equivalent U' R' ↔ diagonal T') ∧
            (∃ W' Z' D' E', PairResolution Q e o W' Z' ∧
              PowerSpace Q e o K e W' ∧ PowerSpace Q e o K e Z' ∧
              PowerSpace Q e o K r D' ∧ PowerSpace Q e o K r E' ∧
              SectionMove T' W' F' ∧ SectionMove T' Z' G' ∧ SectionMove T' D' A' ∧ SectionMove T' E' B' ∧
              SectionProduct Q e o W' W' D' ∧ SectionProduct Q e o W' Z' E' ∧
              MotionGain Q e o U' W' a ∧ MotionGain Q e o U' Z' b ∧
              MotionGain Q e o V' W' b ∧ MotionGain Q e o V' Z' a ∧
              SplitMotion Q K E' U' ∧ SplitMotion Q K E' V' ∧ ¬ Equivalent U' V' ∧
              (∀ N', SplitMotion Q K E' N' → Equivalent N' U' ∨ Equivalent N' V') ∧
              (∀ q, CensusGain Q e o K U' V' D' q ↔ SameRow Q q l) ∧
              (∀ q, CensusGain Q e o K U' V' E' q ↔ SameRow Q q p)) ∧
            ∀ H' I' J', cycle H' I' J' → read H' I' J' →
              (∀ x y u v h, R' x y → AreaOutput Q e o f H' x u →
                AreaOutput Q e o f I' x v → AreaOutput Q e o f J' x h →
                ∃ p q d, IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
                  IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x) ∧
              (∃ A' B' C', pulled T' H' I' J' A' B' C') ∧
              ∀ A' B' C', pulled T' H' I' J' A' B' C' →
                follows U' A' B' C' ∧
                (∀ D', TableAction K D' →
                  (follows D' A' B' C' ↔ Equivalent D' U' ∨ Equivalent D' (Chain U' (am_mul Q e o g)))) ∧
                (∀ D', TableAction K D' → hasMate D' → follows D' A' B' C' → Equivalent D' U') ∧
                TableAction K (Chain U' (am_mul Q e o g)) ∧ TableAction L (Chain U' (am_mul Q e o g)) ∧
                ¬ Equivalent U' (Chain U' (am_mul Q e o g)) ∧
                follows (Chain U' (am_mul Q e o g)) A' B' C' ∧
                ¬ hasMate (Chain U' (am_mul Q e o g)) ∧
                ((∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
                  AreaOutput Q e o f C' x p) ↔ area T') ∧
                (area T' → read A' B' C' ∧ read B' C' A' ∧ read C' A' B') ∧
                ((∀ x y, U' x y ↔ ∃ u v h p q d, AreaOutput Q e o f A' x u ∧
                    AreaOutput Q e o f B' x v ∧ AreaOutput Q e o f C' x h ∧
                    IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
                    IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x) ↔ area T')
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨t,three⟩ := add r e
  obtain ⟨k,four⟩ := add t e
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  obtain ⟨d,p,l,td,tp,tl,dp,dl,diff,gap,sum,_⟩ := particle_third_balance w two three neg
  have rl := az_diff_axis w (ad_axis w (am_reverse w td)) (ad_axis w (am_zero_left (x:=e))) dl
  obtain ⟨_,lin,quad,_⟩ := particle_four_atoms w kc lp two three four
  refine ⟨f,r,t,k,g,h,l,p,d,two,three,four,neg,opp,tl,tp,gap,td,dl,dp,diff,sum,
    particle_composition_obstruction w two diff,particle_primitive_basis w,lin,quad,
    sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨_,ca,cb,_⟩ := particle_factor_six w ph
  obtain ⟨z,bz,norm,_,graph⟩ := particle_factor_gap w kc lp two three ph
  obtain ⟨m,bm,aa,_⟩ := particle_trace_phase w ph neg
  obtain ⟨n,an,bb,_⟩ := particle_trace_phase w (sixth_reverse w ph) neg
  obtain ⟨me,ne,dist,mm,nn,mn,roots⟩ := particle_center_roots w ph aa bb
  obtain ⟨s,ms⟩ := add m n
  have mg := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w bm an (sixth_reverse w ph).2.1 ms) neg)).mp ms
  exact ⟨ca,cb,z,bz,norm,graph,m,n,aa,bb,me,ne,dist,mm,nn,mn,roots,
    particle_covariance_frame w kc lp two three four neg opp ph bz norm tp tl rl gap roots td dp dl sum aa bb mg mm nn mn me ne dist⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_covariance_return
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_mean_return
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_mixing_return
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_rotation_return
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_shared_return
