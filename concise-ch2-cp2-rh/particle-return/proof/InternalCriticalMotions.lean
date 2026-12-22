import InternalPairs

set_option autoImplicit false
set_option genInjectivity false

-- ParticleFactorInverse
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- If two motions add to the input everywhere, each undoes the other.
    For y = R x and z = S y, expand the left argument of ⟨y,R t⟩
    and the right argument of ⟨z,t⟩. They share both summands. -/
theorem particle_factor_inverse (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) :
    ∀ x y, R' x y ↔ S' y x := by
  have undo : ∀ (A' B' : X → X → Prop), TableAction K A' → TableAction K B' →
      (∀ x y z, A' x y → B' x z → IntrinsicSum Q y z x) → ∀ x y, A' x y → B' y x := by
    intro A' B' ca cb sum x y xy
    obtain ⟨u,yu⟩ := ca.total y
    obtain ⟨z,yz⟩ := cb.total y
    obtain ⟨ra,_⟩ := hs_action_linear w kc lp ca
    obtain ⟨rb,_⟩ := hs_action_linear w kc lp cb
    have test : ∀ t a, ap_value Q e o x t a → ap_value Q e o z t a := by
      intro t a xt
      obtain ⟨p,tp⟩ := ca.total t
      obtain ⟨q,tq⟩ := cb.total t
      obtain ⟨b,yt,_⟩ := ap_total w y t
      obtain ⟨c,zp,_⟩ := ap_total w z p
      obtain ⟨d,bc⟩ := (an_group w).reversible.toProbeSum.total b c
      have yp := ap_add w (ra yu tp yt) zp (sum y u z yu yz) bc
      have zt := ah_add_right w zp (rb yz tq yt) (sum t p q tp tq) (an_swap w bc)
      exact ap_compat w zt am_refl am_refl (ap_unique w yp (ra xy tp xt))
    obtain ⟨a,xe,_⟩ := ap_total w x e
    obtain ⟨b,xf,_⟩ := ap_total w x f
    have zx := frame_separates w (particle_primitive_basis w) (test e a xe) xe (test f b xf) xf
    exact cb.respects am_refl ((hs_point_rows w kc lp z x).2.mp zx) yz
  intro x y
  exact ⟨undo R' S' ck dk back x y,
    undo S' R' dk ck (fun t u v tu tv => an_swap w (back t v u tv tu)) y x⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorAxis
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A unit label whose reading vanishes at the second frame direction
    differs from the first label by a unit phase. The adjoint phase
    then acts on every output, since the label is the second input. -/
theorem particle_factor_axis (w : rw_marked Q e o f M D₀ P)
    (frame : PlaneFrame Q e o e u v)
    (label : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (other : ∀ x a, A' x a ↔ ap_value Q e o x p a)
    (unit : ap_value Q e o p p e) (blank : A' v o) :
    ∃ a, NormAt Q e o a e ∧ SectionRatio Q e o F' A' a := by
  obtain ⟨ne,uu,vv,uv⟩ := frame
  have vu : PlaneFrame Q e o e v u := ⟨ne,vv,uu,ap_swap w uv am_star_zero⟩
  have vp : PlaneFrame Q e o e v p := ⟨ne,vv,unit,(other v o).mp blank⟩
  obtain ⟨s,⟨a,sa,prod⟩,su⟩ := frame_phase w vu vp
  have inv := am_reverse w prod
  refine ⟨a,⟨s,am_star_rev w sa,inv⟩,?_⟩
  intro x b c fb ac
  obtain ⟨d,ab,_⟩ := am_total w (ad_axis w inv) b
  have xp := aq_second w ((label x b).mp fb) sa su ab
  exact am_move w ab am_refl am_refl (ap_unique w xp ((other x c).mp ac))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorCancel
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- From equality of two products, cancel the first reading wherever
    it is live. At a zero, translate by its own unit label and subtract.
    The second factor need not be independent of the first one. -/
theorem particle_factor_cancel (w : rw_marked Q e o f M D₀ P)
    (unit : ap_value Q e o u u e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (left : ∀ x a, A' x a ↔ ap_value Q e o x p a)
    (right : ∀ x a, B' x a ↔ ap_value Q e o x q a)
    (total : ∀ x, ∃ c, H' x c)
    (prod : SectionProduct Q e o F' G' H') (alt : SectionProduct Q e o A' B' H')
    (ab : am_mul Q e o a b e) (scale : SectionRatio Q e o F' A' a) :
    SectionRatio Q e o G' B' b := by
  have rb := ad_axis w (am_reverse w ab)
  have step : ∀ x i j k, F' x i → (¬ SameRow Q i o) → G' x j → B' x k → am_mul Q e o b j k := by
    intro x i j k fi nz gj bk
    obtain ⟨m,xp,_⟩ := ap_total w x p
    have ma := (left x m).mpr xp
    have ai := scale x i m fi ma
    have live : ¬ SameRow Q m o := by
      intro zero
      rcases (am_zero w ai).mp zero with ao|io
      · exact am_one_live w ((am_zero w ab).mpr (.inl ao))
      exact nz io
    obtain ⟨l,hl⟩ := total x
    obtain ⟨d,bd,_⟩ := am_total w rb j
    have md := aq_quad w ab (prod x i j l fi gj hl) ai bd am_one_left
    exact am_move w bd am_refl am_refl
      ((am_cancel w live md (alt x m k l ma bk hl)).mpr am_refl)
  intro x j k gj bk
  obtain ⟨i,xu,_⟩ := ap_total w x u
  rcases ro_cases w i with io|live
  · have law := an_group w
    have add := law.reversible.toProbeSum.total
    obtain ⟨y,uy⟩ := add u x
    obtain ⟨l,uv,_⟩ := ap_total w u v
    obtain ⟨m,uq,_⟩ := ap_total w u q
    obtain ⟨s,lj⟩ := add l j
    obtain ⟨t,mk⟩ := add m k
    have fu := (first u e).mpr unit
    have fy := (first y e).mpr (ap_add w unit xu uy ((rc_add_zero w io).mpr am_refl))
    have gy := (second y s).mpr (ap_add w uv ((second x j).mp gj) uy lj)
    have by' := (right y t).mpr (ap_add w uq ((right x k).mp bk) uy mk)
    have bl := step u e l m fu (am_one_live w) ((second u l).mpr uv) ((right u m).mpr uq)
    have bs := step y e s t fy (am_one_live w) gy by'
    obtain ⟨z,bj,_⟩ := am_total w rb j
    exact am_move w bj am_refl am_refl (law.cancel (ag_distrib w lj bl bj bs) mk am_refl)
  exact step x i j k ((first x i).mpr xu) live gj bk


/-- Reciprocal rescaling leaves the actual product unchanged. -/
theorem particle_factor_keep (w : rw_marked Q e o f M D₀ P)
    (first : ∀ x, ∃ a, F' x a) (second : ∀ x, ∃ b, G' x b)
    (prod : SectionProduct Q e o F' G' H')
    (ab : am_mul Q e o a b e)
    (left : SectionRatio Q e o F' A' a) (right : SectionRatio Q e o G' B' b) :
    SectionProduct Q e o A' B' H' := by
  intro x m n k am' bn hk
  obtain ⟨i,fi⟩ := first x
  obtain ⟨j,gj⟩ := second x
  exact aq_quad w ab (prod x i j k fi gj hk) (left x i m fi am') (right x j n gj bn) am_one_left

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorExact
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

theorem particle_factor_total (w : rw_marked Q e o f M D₀ P)
    (label : ∀ x a, F' x a ↔ ap_value Q e o x u a) : ∀ x, ∃ a, F' x a := by
  intro x
  obtain ⟨a,xa,_⟩ := ap_total w x u
  exact ⟨a,(label x a).mpr xa⟩


theorem particle_factor_swap (w : rw_marked Q e o f M D₀ P)
    (label : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (prod : SectionProduct Q e o F' G' H') : SectionProduct Q e o G' F' H' :=
  fun x i j k gi fj hk => aq_comm w (prod x j i k fj gi hk) ((label x i).mp gi).1


/-- At a zero of the first reading, one of the alternative factors
    must vanish. Only this one factor has to be matched on that axis. -/
theorem particle_factor_exact (w : rw_marked Q e o f M D₀ P)
    (basis : PlaneFrame Q e o e u i)
    (pu : ap_value Q e o p p e) (qu : ap_value Q e o q q e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (left : ∀ x a, A' x a ↔ ap_value Q e o x p a)
    (right : ∀ x a, B' x a ↔ ap_value Q e o x q a)
    (total : ∀ x, ∃ c, H' x c) (prod : SectionProduct Q e o F' G' H') :
    SectionProduct Q e o A' B' H' ↔
    (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
      SectionRatio Q e o F' A' a ∧ SectionRatio Q e o G' B' b) ∨
    (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
      SectionRatio Q e o F' B' a ∧ SectionRatio Q e o G' A' b) := by
  have ft := particle_factor_total w first
  have gt := particle_factor_total w second
  constructor
  · intro alt
    obtain ⟨z,hz⟩ := total i
    obtain ⟨y,gy⟩ := gt i
    have zero := (first i o).mpr (ap_swap w basis.2.2.2 am_star_zero)
    have zo := (am_zero w (prod i o y z zero gy hz)).mpr (.inl am_refl)
    obtain ⟨m,am'⟩ := particle_factor_total w left i
    obtain ⟨n,bn⟩ := particle_factor_total w right i
    rcases (am_zero w (alt i m n z am' bn hz)).mp zo with mo|no
    · have blank := (left i o).mpr (ap_compat w ((left i m).mp am') am_refl am_refl mo)
      obtain ⟨a,⟨b,star,ab⟩,ratio⟩ := particle_factor_axis w basis first left pu blank
      exact .inl ⟨a,b,star,ab,ratio,particle_factor_cancel w basis.2.1 first second left right
        total prod alt ab ratio⟩
    have blank := (right i o).mpr (ap_compat w ((right i n).mp bn) am_refl am_refl no)
    obtain ⟨a,⟨b,star,ab⟩,ratio⟩ := particle_factor_axis w basis first right qu blank
    exact .inr ⟨a,b,star,ab,ratio,particle_factor_cancel w basis.2.1 first second right left
      total prod (particle_factor_swap w right alt) ab ratio⟩
  rintro (⟨a,b,_,ab,fa,gb⟩|⟨a,b,_,ab,fb,ga⟩)
  · exact particle_factor_keep w ft gt prod ab fa gb
  exact particle_factor_swap w left (particle_factor_keep w ft gt prod ab fb ga)


/-- Only individual completions are required, including when both
    factors are on the same line or their labels are oblique. -/
theorem particle_factor_class (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (left : ∃ A', PairResolution Q e o F' A')
    (right : ∃ B', PairResolution Q e o G' B')
    (total : ∀ x, ∃ c, H' x c) (prod : SectionProduct Q e o F' G' H')
    (other : ∃ C', PairResolution Q e o A' C') (last : ∃ D', PairResolution Q e o B' D') :
    SectionProduct Q e o A' B' H' ↔
    (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
      SectionRatio Q e o F' A' a ∧ SectionRatio Q e o G' B' b) ∨
    (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
      SectionRatio Q e o F' B' a ∧ SectionRatio Q e o G' A' b) := by
  obtain ⟨_,f1⟩ := left
  obtain ⟨_,g1⟩ := right
  obtain ⟨_,a1⟩ := other
  obtain ⟨_,b1⟩ := last
  obtain ⟨_,_,basis,lf,_⟩ := (particle_resolution_labels w kc lp).mp f1
  obtain ⟨_,_,_,lg,_⟩ := (particle_resolution_labels w kc lp).mp g1
  obtain ⟨_,_,pu,la,_⟩ := (particle_resolution_labels w kc lp).mp a1
  obtain ⟨_,_,qu,lb,_⟩ := (particle_resolution_labels w kc lp).mp b1
  exact particle_factor_exact w basis pu.2.1 qu.2.1 lf lg la lb total prod

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorMotion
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- One shared action preserving a product acts on its two normalized
    factors by reciprocal phases, possibly interchanging their roles. -/
theorem particle_factor_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (basis : PlaneFrame Q e o e u i) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (total : ∀ x, ∃ c, H' x c) (prod : SectionProduct Q e o F' G' H')
    (ck : TableAction K R') (pres : SectionMove R' H' H') :
    (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b) ∨
    (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
      (∀ x y i j, R' x y → F' x i → G' y j → am_mul Q e o a i j) ∧
      (∀ x y i j, R' x y → G' x i → F' y j → am_mul Q e o b i j)) := by
  obtain ⟨p,pu⟩ := ck.onto u
  obtain ⟨q,qv⟩ := ck.onto v
  obtain ⟨lin,_⟩ := hs_action_linear w kc lp (hs_action_reverse ck)
  have pp := lin (x:=u) (u:=p) (y:=u) (v:=p) pu pu basis.2.1
  have qq := lin (x:=v) (u:=q) (y:=v) (v:=q) qv qv vv
  let A' := fun x a => ap_value Q e o x p a
  let B' := fun x a => ap_value Q e o x q a
  have left : SectionMove R' A' F' := by
    intro x y xy z
    exact (particle_primitive_move w kc lp ck pu x y xy z).trans (first y z).symm
  have right : SectionMove R' B' G' := by
    intro x y xy z
    exact (particle_primitive_move w kc lp ck qv x y xy z).trans (second y z).symm
  have alt : SectionProduct Q e o A' B' H' := by
    intro x j k m aj bk hm
    obtain ⟨y,xy⟩ := ck.total x
    exact prod y j k m ((left xy j).mp aj) ((right xy k).mp bk) ((pres xy m).mp hm)
  have options := (particle_factor_exact w basis pp qq first second
    (A':=A') (B':=B') (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) total prod).mp alt
  rcases options with ⟨a,b,star,ab,fa,gb⟩|⟨a,b,star,ab,fb,ga⟩
  · exact .inl ⟨a,b,star,ab,
      fun x y j k xy fj fk => fa x j k fj ((left xy k).mpr fk),
      fun x y j k xy gj gk => gb x j k gj ((right xy k).mpr gk)⟩
  exact .inr ⟨a,b,star,ab,
    fun x y j k xy fj gk => fb x j k fj ((right xy k).mpr gk),
    fun x y j k xy gj fk => ga x j k gj ((left xy k).mpr fk)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorTrace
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Reading the inverse motion restores the multiplier paired to a. -/
theorem particle_factor_reciprocal (w : rw_marked Q e o f M D₀ P)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (ab : am_mul Q e o a b e) (gain : MotionGain Q e o R' F' a) :
    MotionGain Q e o S' F' b := by
  intro x y i j xy fi fj
  obtain ⟨k,bk,_⟩ := am_total w (ad_axis w (am_reverse w ab)) i
  have ek := am_compose w (am_reverse w ab) (gain y x j i ((inv y x).mpr xy) fj fi) bk
  exact am_move w bk am_refl am_refl (am_congr w ek am_one_left am_refl am_refl)


/-- Evaluate the return sum just at the first recovered unit label.
    Its two readings are the two multipliers themselves. -/
theorem particle_factor_trace (w : rw_marked Q e o f M D₀ P)
    (unit : ap_value Q e o u u e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (ab : am_mul Q e o a b e)
    (fg : MotionGain Q e o R' F' a) (fs : MotionGain Q e o S' F' b) :
    IntrinsicSum Q a b e := by
  obtain ⟨y,uy⟩ := ck.total u
  obtain ⟨z,uz⟩ := dk.total u
  obtain ⟨i,yu,_⟩ := ap_total w y u
  obtain ⟨j,zu,_⟩ := ap_total w z u
  have fe := (first u e).mpr unit
  have ai := fg u y e i uy fe ((first y i).mpr yu)
  have bj := fs u z e j uz fe ((first z j).mpr zu)
  have ia := am_congr w ai (am_one_right w (ad_axis w ab)) am_refl am_refl
  have jb := am_congr w bj (am_one_right w (ad_axis w (am_reverse w ab))) am_refl am_refl
  obtain ⟨n,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  exact (ag_rows w ia jb (ap_unique w (ap_add w yu zu (back u y z uy uz) ij) unit)).mp ij


/-- The action on a reading also determines the action on its label.
    Compare against the two recovered frame points, using surjectivity. -/
theorem particle_factor_eigen (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (ck : TableAction K R') (star : am_star Q e o a b)
    (ab : am_mul Q e o a b e) (fg : MotionGain Q e o R' F' a)
    (uy : R' u y) : am_mul Q e o a u y := by
  obtain ⟨z,az,_⟩ := am_total w (ad_axis w ab) u
  have agreeAt : ∀ t, ∃ h, ap_value Q e o z t h ∧ ap_value Q e o y t h := by
    intro t
    obtain ⟨x,xt⟩ := ck.onto t
    obtain ⟨i,xu,_⟩ := ap_total w x u
    obtain ⟨j,tu,_⟩ := ap_total w t u
    have aj := fg x t i j xt ((first x i).mpr xu) ((first t j).mpr tu)
    obtain ⟨d,bd,_⟩ := am_total w (ad_axis w (am_reverse w ab)) j
    have ed := am_compose w (am_reverse w ab) aj bd
    have bi := am_move w bd am_refl am_refl (am_congr w ed am_one_left am_refl am_refl)
    obtain ⟨h,_,ih,_⟩ := am_star_total w xu.1
    exact ⟨h,ap_swap w (aq_second w tu star az bi) ih,
      ap_swap w ((hs_action_linear w kc lp ck).1 xt uy xu) ih⟩
  obtain ⟨_,ze,ye⟩ := agreeAt e
  obtain ⟨_,zf,yf⟩ := agreeAt f
  exact am_move w az am_refl am_refl
    (frame_separates w (particle_primitive_basis w) ze ye zf yf)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorExchange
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Exchange with reciprocal multipliers squares to the identity on
    the first factor. The two consecutive return sums would give
    1 + 1 = h and h + h = 1 there, contrary to liveness of three. -/
theorem particle_factor_exchange (w : rw_marked Q e o f M D₀ P)
    (unit : ap_value Q e o u u e) (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (ck : TableAction K R') (cycle : ∀ x y z, R' x y → R' y z → IntrinsicSum Q x z y)
    (ab : am_mul Q e o a b e)
    (fg : ∀ x y i j, R' x y → F' x i → G' y j → am_mul Q e o a i j)
    (gf : ∀ x y i j, R' x y → G' x i → F' y j → am_mul Q e o b i j) : False := by
  have twice : ∀ x y z c, R' x y → R' y z → F' x c → ap_value Q e o z u c := by
    intro x y z c xy yz fc
    obtain ⟨d,gd⟩ := particle_factor_total w second y
    obtain ⟨m,fm⟩ := particle_factor_total w first z
    have cm := am_compose w (am_reverse w ab) (fg x y c d xy fc gd) (gf y z d m yz gd fm)
    exact ap_compat w ((first z m).mp fm) am_refl am_refl (am_congr w cm am_one_left am_refl am_refl)
  obtain ⟨y,uy⟩ := ck.total u
  obtain ⟨z,yz⟩ := ck.total y
  obtain ⟨t,zt⟩ := ck.total z
  have zu := twice u y z e uy yz ((first u e).mpr unit)
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  obtain ⟨h,ee⟩ := add e e
  have yu := ap_add w unit zu (cycle u y z uy yz) ee
  have tu := twice y z t h yz zt ((first y h).mpr yu)
  obtain ⟨k,hh⟩ := add h h
  have ke := ap_unique w (ap_add w yu tu (cycle y z t yz zt) hh) zu
  obtain ⟨s,he⟩ := add h e
  have es := az_rotate w ee (an_swap w he) ((ag_rows w am_refl am_refl ke).mp hh)
  exact roc_live w (rc_succ (count_one w) ee) he
    (law.cancel es (law.reversible.toProbeSum.zero (ra_origin w) e).2 am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorSix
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The phases whose sum and product both return the unit are conjugate
    critical readings. They are distinct, and interchanging the two
    accounts for every other solution, up to agreement of rows. -/
theorem particle_factor_six (w : rw_marked Q e o f M D₀ P)
    (pair : SixthPair Q e o a b) :
    am_star Q e o a b ∧ Critical Q e o a ∧ Critical Q e o b ∧
      (¬ SameRow Q a b) ∧ ∀ c d, SixthPair Q e o c d →
        (SameRow Q c a ∧ SameRow Q d b) ∨ (SameRow Q c b ∧ SameRow Q d a) := by
  have g := an_group w
  obtain ⟨n,neg⟩ := g.reversible.onto e o
  have na : ¬ SameRow Q a o := fun z => am_one_live w ((am_zero w pair.2.2).mpr (.inl z))
  obtain ⟨_,star,mul⟩ := sixth_norm w (z:=a) ⟨n,sixth_cube w pair neg,sign_unit w neg⟩
  have ab := am_star_move w star am_refl ((am_cancel w na mul pair.2.2).mpr am_refl)
  have apart : ∀ u v, SixthPair Q e o u v → ¬ SameRow Q u v := by
    intro u v h uv
    have uu := am_move w h.2.2 am_refl (am_rev uv) am_refl
    rcases an_order_two w uu with eu|eu
    · have vo := g.cancel h.2.1 (g.reversible.toProbeSum.zero (ra_origin w) u).2 eu
      exact am_one_live w ((am_zero w h.2.2).mpr (.inr vo))
    obtain ⟨k,ee⟩ := g.reversible.toProbeSum.total e e
    have sum := (ag_rows w am_refl (am_rev uv) am_refl).mp h.2.1
    exact roc_live w (rc_succ (count_one w) ee) (raq_neg_add w eu eu ee sum) am_refl
  refine ⟨ab,⟨b,ab,pair.2.1⟩,⟨a,am_star_rev w ab,an_swap w pair.2.1⟩,apart a b pair,?_⟩
  intro c d other
  rcases sixth_odd w pair neg (sixth_cube w other neg) with cn|ca|cb
  · have ec := (ag_rows w am_refl (am_rev cn) am_refl).mp neg
    have nc : ¬ SameRow Q c o := fun z => am_one_live w ((am_zero w other.2.2).mpr (.inl z))
    exact False.elim (apart c d other ((am_cancel w nc (sign_unit w ec) other.2.2).mpr am_refl))
  · exact .inl ⟨ca,g.cancel ((ag_rows w ca am_refl am_refl).mp other.2.1) pair.2.1 am_refl⟩
  exact .inr ⟨cb,g.cancel ((ag_rows w cb am_refl am_refl).mp other.2.1) (an_swap w pair.2.1) am_refl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorSelect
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A single product invariant and the complementary return sum
    force the primitive pair to be complete. The second motion need
    not be assumed to preserve the product. -/
theorem particle_factor_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (left : ∃ A', PairResolution Q e o F' A')
    (right : ∃ B', PairResolution Q e o G' B')
    (total : ∀ x, ∃ c, H' x c) (prod : SectionProduct Q e o F' G' H')
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) (pres : SectionMove R' H' H') :
    PairResolution Q e o F' G' ∧
      ∃ a b, SixthPair Q e o a b ∧ MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
      MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a := by
  obtain ⟨_,f1⟩ := left
  obtain ⟨_,g1⟩ := right
  obtain ⟨u,i,basis,first,_⟩ := (particle_resolution_labels w kc lp).mp f1
  obtain ⟨v,_,other,second,_⟩ := (particle_resolution_labels w kc lp).mp g1
  have inv := particle_factor_inverse w kc lp ck dk back
  have cycle : ∀ x y z, R' x y → R' y z → IntrinsicSum Q x z y :=
    fun x y z xy yz => an_swap w (back y z x yz ((inv x y).mp xy))
  have cases' := particle_factor_motion w kc lp basis other.2.1 first second total prod ck pres
  rcases cases' with ⟨a,b,star,ab,fg,gg⟩|⟨a,b,_,ab,fg,gf⟩
  · have fs := particle_factor_reciprocal w inv ab fg
    have gs := particle_factor_reciprocal w inv (am_reverse w ab) gg
    have pair : SixthPair Q e o a b := ⟨ad_axis w (am_reverse w ab),
      particle_factor_trace w basis.2.1 first ck dk back ab fg fs,ab⟩
    refine ⟨(particle_product_pair w kc lp basis.2.1 other.2.1 first second).mpr ?_,
      a,b,pair,fg,gg,fs,gs⟩
    obtain ⟨y,uy⟩ := ck.total u
    have ay := particle_factor_eigen w kc lp first ck star ab fg uy
    obtain ⟨d,uv,_⟩ := ap_total w u v
    obtain ⟨z,az,_⟩ := am_total w (ad_axis w ab) d
    have yz := ap_linear w uv ay az
    have bz := gg u y d z uy ((second u d).mpr uv) ((second y z).mpr yz)
    rcases ro_cases w d with zero|live
    · exact ap_compat w uv am_refl am_refl zero
    have same := (am_cancel w live (aq_comm w az uv.1) (aq_comm w bz uv.1)).mpr am_refl
    exact False.elim ((particle_factor_six w pair).2.2.2.1 same)
  exact False.elim (particle_factor_exchange w basis.2.1 first second ck cycle ab fg gf)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorScale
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The two phases can vary independently while the full comparison returns.
    Scale the sections inside the compact span and preserve the two summands of
    the diagonal separately. -/
theorem particle_factor_scale (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (pa : NormAt Q e o a e) (pb : NormAt Q e o b e) :
    ∃ A' B', PairResolution Q e o A' B' ∧
      SectionRatio Q e o F' A' a ∧ SectionRatio Q e o G' B' b := by
  obtain ⟨sf,sg,diag⟩ := (particle_diagonal_exact w kc lp two three).mp pair
  refine ⟨SectionScale Q e o a F',SectionScale Q e o b G',?_,?_,?_⟩
  · refine (particle_diagonal_exact w kc lp two three).mpr ⟨?_,?_,?_⟩
    · obtain ⟨_,sa,_⟩ := pa
      exact fun S col mul add eq => mul a F' (am_star_axis w sa) (sf S col mul add eq)
    · obtain ⟨_,sb,_⟩ := pb
      exact fun S col mul add eq => mul b G' (am_star_axis w sb) (sg S col mul add eq)
    rintro x y z ⟨u,fu,au⟩ ⟨v,gv,bv⟩
    obtain ⟨n,⟨p,q,up,vq,pq⟩,xx⟩ := diag x u v fu gv
    exact ⟨n,⟨p,q,particle_diagonal_phase w pa up au,particle_diagonal_phase w pb vq bv,pq⟩,xx⟩
  · rintro x y z fy ⟨u,fu,au⟩
    exact am_move w au am_refl (particle_section_single w kc two three sf fu fy) am_refl
  rintro x y z gy ⟨v,gv,bv⟩
  exact am_move w bv am_refl (particle_section_single w kc two three sg gv gy) am_refl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorRealize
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Each of the two phase assignments is realized by a common motion.
    The construction compares exact outputs at the original unit. -/
theorem particle_factor_realize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G') (ph : SixthPair Q e o a b) :
    ∃ R', TableAction K R' ∧ TableAction L R' ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b := by
  have star := (particle_factor_six w ph).1
  obtain ⟨A',B',scaled,fa,gb⟩ := particle_factor_scale w kc lp two three pair
    (a:=a) (b:=b) ⟨b,star,ph.2.2⟩ ⟨a,am_star_rev w star,am_reverse w ph.2.2⟩
  obtain ⟨R',ck,cl,graph,_⟩ := particle_square_motion w kc lp scaled pair
  exact ⟨R',ck,cl,fun x y i j xy fi fj => fa x i j fi (((graph x y).mp xy j).1.mpr fj),
    fun x y i j xy gi gj => gb x i j gi (((graph x y).mp xy j).2.mpr gj)⟩


theorem particle_factor_preserve (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (sh : SectionSpan Q e o (fun _ => True) K H') (prod : SectionProduct Q e o F' G' H')
    (ab : am_mul Q e o a b e) (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b) :
    SectionMove R' H' H' := by
  intro x y xy z
  obtain ⟨i,fi⟩ := pair.1.1 x
  obtain ⟨j,gj⟩ := pair.2.1.1 x
  obtain ⟨l,fl⟩ := pair.1.1 y
  obtain ⟨m,gm⟩ := pair.2.1.1 y
  obtain ⟨s,hs⟩ := (particle_span w kc two three sh x).1
  obtain ⟨t,ht⟩ := (particle_span w kc two three sh y).1
  have lm := aq_quad w ab (prod x i j s fi gj hs) (fr x y i l xy fi fl) (gr x y j m xy gj gm) am_one_left
  have st := am_congr w lm (prod y l m t fl gm ht) am_refl am_refl
  exact ⟨fun hz => particle_section_rows w kc sh ht
    (am_trans (am_rev st) (particle_section_single w kc two three sh hs hz)),
    fun hz => particle_section_rows w kc sh hs
      (am_trans st (particle_section_single w kc two three sh ht hz))⟩


/-- The sum of the two outputs has both original coordinates. -/
theorem particle_factor_sum (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : PairResolution Q e o F' G') (ph : SixthPair Q e o a b)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a) :
    ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x := by
  obtain ⟨u,v,basis,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  intro x y z xy xz
  obtain ⟨i,fi⟩ := pair.1.1 x
  obtain ⟨j,gj⟩ := pair.2.1.1 x
  obtain ⟨l,fl⟩ := pair.1.1 y
  obtain ⟨m,gm⟩ := pair.2.1.1 y
  obtain ⟨n,fn⟩ := pair.1.1 z
  obtain ⟨p,gp⟩ := pair.2.1.1 z
  have law := an_group w
  obtain ⟨t,yz⟩ := law.reversible.toProbeSum.total y z
  have ln := ad_right w law ph.2.1 (fr x y i l xy fi fl) (fs x z i n xz fi fn) am_one_left
  have mp := ad_right w law (an_swap w ph.2.1) (gr x y j m xy gj gm) (gs x z j p xz gj gp) am_one_left
  have tu := ap_add w ((first y l).mp fl) ((first z n).mp fn) yz ln
  have tv := ap_add w ((second y m).mp gm) ((second z p).mp gp) yz mp
  have tx := frame_separates w basis tu ((first x i).mp fi) tv ((second x j).mp gj)
  exact (ag_rows w am_refl am_refl tx).mp yz

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorUnique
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Agreement of the two gains forces agreement of the entire graph. -/
theorem particle_factor_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : PairResolution Q e o F' G') (ck : TableAction K R') (dk : TableAction K S')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' c) (gs : MotionGain Q e o S' G' d)
    (ac : SameRow Q a c) (bd : SameRow Q b d) :
    Equivalent R' S' := by
  obtain ⟨u,v,basis,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  have same : ∀ x y z, R' x y → S' x z → SameRow (KernelEdges K) y z := by
    intro x y z xy xz
    obtain ⟨i,fi⟩ := pair.1.1 x
    obtain ⟨j,gj⟩ := pair.2.1.1 x
    obtain ⟨l,fl⟩ := pair.1.1 y
    obtain ⟨m,gm⟩ := pair.2.1.1 y
    obtain ⟨n,fn⟩ := pair.1.1 z
    obtain ⟨p,gp⟩ := pair.2.1.1 z
    have ln := am_congr w (fr x y i l xy fi fl) (fs x z i n xz fi fn) ac am_refl
    have mp := am_congr w (gr x y j m xy gj gm) (gs x z j p xz gj gp) bd am_refl
    exact (hs_point_rows w kc lp y z).2.mp (frame_separates w basis
      (ap_compat w ((first y l).mp fl) am_refl am_refl ln) ((first z n).mp fn)
      (ap_compat w ((second y m).mp gm) am_refl am_refl mp) ((second z p).mp gp))
  intro x y
  constructor
  · intro xy
    obtain ⟨z,xz⟩ := dk.total x
    exact dk.respects am_refl (am_rev (same x y z xy xz)) xz
  intro xy
  obtain ⟨z,xz⟩ := ck.total x
  exact ck.respects am_refl (same x z y xz xy) xz


theorem particle_factor_apart (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : PairResolution Q e o F' G') (ph : SixthPair Q e o a b)
    (ck : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (fs : MotionGain Q e o S' F' b) :
    ¬ Equivalent R' S' := by
  intro same
  obtain ⟨u,_,frame,first,_⟩ := (particle_resolution_labels w kc lp).mp pair
  obtain ⟨y,uy⟩ := ck.total u
  obtain ⟨i,fi⟩ := pair.1.1 y
  have fe := (first u e).mpr frame.2.1
  have ai := fr u y e i uy fe fi
  have bi := fs u y e i ((same u y).mp uy) fe fi
  have ae := am_one_right w (ad_axis w ph.2.2)
  have be := am_one_right w ph.1
  exact (particle_factor_six w ph).2.2.2.1
    (am_trans (am_congr w ae ai am_refl am_refl) (am_congr w bi be am_refl am_refl))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorTest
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A motion preserves the given reading exactly. Its displacement
    also preserves the table. Only one motion must preserve the
    reading, and no inverse or phase is specified. -/
def SplitMotion (Q : X → X → Prop) (K : X → X → X → Prop) (H' R' : X → X → Prop) : Prop :=
  TableAction K R' ∧ SectionMove R' H' H' ∧
    ∃ S', TableAction K S' ∧ ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorPeriod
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Three steps negate every point. This uses only the two isometries
    whose outputs add to the input, before any test of a product. -/
theorem particle_factor_three (w : rw_marked Q e o f M D₀ P)
    (cycle : ∀ x y z, R' x y → R' y z → IntrinsicSum Q x z y)
    (xy : R' x y) (yz : R' y z) (zi : R' z i) :
    IntrinsicSum Q x i o := by
  have law := an_group w
  obtain ⟨d,xi⟩ := law.reversible.toProbeSum.total x i
  have zd := az_rotate w (an_swap w (cycle x y z xy yz)) xi (cycle y z i yz zi)
  have zero := law.cancel zd (law.reversible.toProbeSum.zero (ra_origin w) z).2 am_refl
  exact (ag_rows w am_refl am_refl zero).mp xi


/-- The second iterate cannot fix a live point. Otherwise its first
    image would equal both twice the input and its negative. -/
theorem particle_factor_second (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sum : IntrinsicSum Q x z y) (neg : IntrinsicSum Q x i o)
    (yi : SameRow Q y i) (xz : SameRow Q x z) : SameRow Q x o := by
  have xx := (ag_rows w am_refl (am_rev xz) am_refl).mp sum
  have ry := (ri_double w two).mpr xx
  have rt := an_sum_axis w (ad_axis w ry) am_unit three
  obtain ⟨k,tk,_⟩ := am_total w rt x
  have yx := ad_right w (an_group w) three ry am_one_left tk
  have ko := (an_group w).single ((ag_rows w yi am_refl am_refl).mp yx) (an_swap w neg)
  rcases (am_zero w tk).mp ko with to'|xo
  · exact False.elim (roc_live w (rc_succ (count_one w) two) three to')
  exact xo


theorem particle_factor_period (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (test : SplitMotion Q K H' R') :
    ∀ x y z i j l m, R' x y → R' y z → R' z i → R' i j → R' j l → R' l m →
      IntrinsicSum Q x i o ∧ SameRow Q x m ∧
        ((¬ SameRow Q x o) → (¬ SameRow Q x y) ∧ (¬ SameRow Q x z) ∧
          (¬ SameRow Q x i) ∧ (¬ SameRow Q x j) ∧ ¬ SameRow Q x l) := by
  obtain ⟨ck,_,S',dk,back⟩ := test
  have inv := particle_factor_inverse w kc lp ck dk back
  have cycle : ∀ x y z, R' x y → R' y z → IntrinsicSum Q x z y :=
    fun x y z xy yz => an_swap w (back y z x yz ((inv x y).mp xy))
  intro x y z i j l m xy yz zi ij jl lm
  have xi := particle_factor_three w cycle xy yz zi
  have im := particle_factor_three w cycle ij jl lm
  have xm := an_unique w (an_swap w xi) im
  have next : ∀ {x y u v}, R' x y → R' u v → SameRow Q x u → SameRow Q y v := by
    intro x y u v xy uv xu
    exact (hs_action_linear w kc lp ck).2.1
      (ck.respects ((hs_point_rows w kc lp x u).2.mp xu) am_refl xy) uv
  refine ⟨xi,xm,?_⟩
  intro live
  have line := cycle x y z xy yz
  have second : ¬ SameRow Q x z := fun xz =>
    live (particle_factor_second w two three line xi (next xy zi xz) xz)
  have first : ¬ SameRow Q x y := fun eq => second (am_trans eq (next xy yz eq))
  exact ⟨first,second,fun eq => live ((an_fixed w xi).mp eq),
    fun eq => second (am_trans xm (am_rev (next yz lm (next xy jl eq)))),
    fun eq => first (am_trans xm (am_rev (next xy lm eq)))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorComplete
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

theorem particle_factor_flip (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : PairResolution Q e o F' G') : PairResolution Q e o G' F' := by
  obtain ⟨u,v,⟨ne,uu,vv,uv⟩,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  exact (particle_resolution_labels w kc lp).mpr
    ⟨v,u,⟨ne,vv,uu,ap_swap w uv am_star_zero⟩,second,first⟩


/-- Both reciprocal motions occur. For any fixed unit and product
    their graphs are exhaustive, with no choice of an orientation. -/
theorem particle_factor_complete (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (sh : SectionSpan Q e o (fun _ => True) K H') (prod : SectionProduct Q e o F' G' H')
    (ph : SixthPair Q e o a b) :
    ∃ R' S', SplitMotion Q K H' R' ∧ SplitMotion Q K H' S' ∧
      TableAction L R' ∧ TableAction L S' ∧
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
      (∀ x y, R' x y ↔ S' y x) ∧ (¬ Equivalent R' S') ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
      MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
      ∀ T', SplitMotion Q K H' T' → Equivalent T' R' ∨ Equivalent T' S' := by
  obtain ⟨R',ck,cl,fr,gr⟩ := particle_factor_realize w kc lp two three pair ph
  obtain ⟨S',dk,dl,fs,gs⟩ := particle_factor_realize w kc lp two three pair (sixth_reverse w ph)
  have back := particle_factor_sum w kc lp pair ph fr gr fs gs
  have pres : SectionMove R' H' H' := particle_factor_preserve w kc two three pair sh prod ph.2.2 fr gr
  have other : SectionMove S' H' H' := particle_factor_preserve w kc two three pair sh prod (am_reverse w ph.2.2) fs gs
  refine ⟨R',S',⟨ck,pres,S',dk,back⟩,⟨dk,other,R',ck,fun x y z xy xz =>
    an_swap w (back x z y xz xy)⟩,cl,dl,back,particle_factor_inverse w kc lp ck dk back,
    particle_factor_apart w kc lp pair ph ck fr fs,fr,gr,fs,gs,?_⟩
  rintro T' ⟨tk,keep,U',uk,sum⟩
  obtain ⟨_,c,d,six,ft,gt,_⟩ := particle_factor_select w kc lp ⟨_,pair⟩
    ⟨_,particle_factor_flip w kc lp pair⟩ (fun x => (particle_span w kc two three sh x).1)
    prod tk uk sum keep
  rcases (particle_factor_six w ph).2.2.2.2 c d six with ⟨ca,db⟩|⟨cb,da⟩
  · exact .inl (particle_factor_unique w kc lp pair tk ck ft gt fr gr ca db)
  exact .inr (particle_factor_unique w kc lp pair tk dk ft gt fs gs cb da)


theorem particle_factor_iff (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (left : ∃ A', PairResolution Q e o F' A')
    (right : ∃ B', PairResolution Q e o G' B')
    (sh : SectionSpan Q e o (fun _ => True) K H') (prod : SectionProduct Q e o F' G' H') :
    (∃ R', SplitMotion Q K H' R') ↔ PairResolution Q e o F' G' := by
  constructor
  · rintro ⟨R',ck,pres,S',dk,back⟩
    exact (particle_factor_select w kc lp left right (fun x => (particle_span w kc two three sh x).1)
      prod ck dk back pres).1
  intro pair
  obtain ⟨a,b,ph⟩ := sixth_pair w
  obtain ⟨R',_,test,_⟩ := particle_factor_complete w kc lp two three pair sh prod ph
  exact ⟨R',test⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorEven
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- On a ray, the odd parts at opposite inputs cancel. Evenness gives
    the same output for both signs, so it must equal the quadratic term.
    This also applies to the zero scale. -/
theorem particle_factor_even_ray (w : rw_marked Q e o f M D₀ P)
    (even : ∀ x y, IntrinsicSum Q x y o → ∀ z, H' x z ↔ H' y z)
    (law : RayLaw Q e o H' x o b c d) (sx : am_mul Q e o s x y)
    (ss : am_mul Q e o s s u) (hy : H' y z) : am_mul Q e o u c z := by
  obtain ⟨p,sp,_⟩ := (an_group w).inverse s
  obtain ⟨v,px,_⟩ := am_total w (az_diff_axis w (ad_axis w sx) (am_null w) sp) x
  have yv := ad_right w (an_group w) sp sx px am_zero_left
  have hv := (even y v yv z).mp hy
  obtain ⟨_,_,_,_,_,uc,_,_,_,kl,gk,gl⟩ :=
    particle_diagonal_split w sp ss (law s y z sx hy) (law p v z px hv)
  have ko := (an_fixed w kl).mp ((an_group w).cancel gk gl am_refl)
  exact am_move w uc am_refl am_refl ((rc_add_zero w ko).mp gk)


/-- Centering removes the constant. The coefficient detected at the
    unit scale therefore controls every displacement of the same ray. -/
theorem particle_factor_even (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H') (center : H' o o)
    (even : ∀ x y, IntrinsicSum Q x y o → ∀ z, H' x z ↔ H' y z) :
    PowerSpace Q e o K r H' := by
  refine ⟨sh,?_⟩
  intro s x y z sx hx
  obtain ⟨b,c,d,law,_⟩ := particle_diagonal_coeff w kc two three sh center x
  have cz : SameRow Q c z := am_congr w am_one_left
    (particle_factor_even_ray w even law am_one_left am_one_left hx) am_refl am_refl
  obtain ⟨u,ss,_⟩ := am_total w (ad_axis w sx) s
  obtain ⟨v,hy⟩ := (particle_span w kc two three sh y).1
  exact ⟨u,v,rpow_succ (rpow_one w (ad_axis w sx)) two ss,
    am_move w (particle_factor_even_ray w even law sx ss hy) am_refl cz am_refl,hy⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorDivide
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Vanishing at the second frame point removes the pure second
    square from the quadratic. The other coefficients give one label
    for the remaining linear factor. No division by an input coordinate
    is needed, including on the entire vanishing axis. -/
theorem particle_factor_divide (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (zero : H' f o) :
    ∃ v, SectionProduct Q e o (fun x a => ap_value Q e o x e a)
      (fun x a => ap_value Q e o x v a) H' := by
  obtain ⟨a,b,c,ra,rb,_,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  have null := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have north : BlockTwo Q e o f f o o e o :=
    ⟨o,e,o,o,o,e,⟨am_null w,am_unit,f,am_one_left,(null f).1⟩,
      ⟨am_zero_left,am_zero_left,am_one_left,am_zero_left,am_one_left,am_zero_left,am_one_left⟩,am_refl⟩
  obtain ⟨y,hy,cy⟩ := fit f o o e o north
  have sc : Blend Q e o o o e o a b c o c :=
    ⟨o,o,c,o,c,o,am_zero_left,am_zero_left,am_one_left,am_zero_left,(null c).1,(null o).1,(null c).2⟩
  have co := am_trans (particle_blend_same w sc cy) (particle_section_single w kc two three ph.1 hy zero)
  obtain ⟨v,pair⟩ := particle_frame_dual w ra rb
  refine ⟨v,?_⟩
  intro x l k h xe xv xh
  obtain ⟨p,q,point⟩ := particle_frame_at w x
  obtain ⟨A,B,C,D,E,F,G,terms⟩ := particle_plane_terms w point.1 point.2.1
  obtain ⟨rA,rB,rC,_⟩ := particle_plane_aligned w terms
  obtain ⟨g,xg,read⟩ := fit x A B C o ⟨p,q,D,E,F,G,point,terms,am_refl⟩
  obtain ⟨i,pa,_⟩ := am_total w point.1 a
  obtain ⟨j,qb,_⟩ := am_total w point.2.1 b
  obtain ⟨s,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have xs := pair x p q i j s point pa qb ij
  obtain ⟨m,Aa,_⟩ := am_total w rA a
  obtain ⟨n,Bb,_⟩ := am_total w rB b
  obtain ⟨d,ps,_⟩ := am_total w point.1 s
  have mn := ag_distrib w ij (particle_reassociate w terms.1 pa Aa)
    (particle_reassociate w terms.2.1 qb Bb) ps
  have same : Blend Q e o A B C o a b c o d :=
    ⟨m,n,o,o,m,n,Aa,Bb,am_move w (am_zero_right w rC) am_refl (am_rev co) am_refl,
      am_zero_left,(null m).2,(null n).2,mn⟩
  have dh := am_trans (particle_blend_same w same read) (particle_section_single w kc two three ph.1 xg xh)
  obtain ⟨rp,_,_,qf,sum⟩ := point
  exact am_move w ps (ap_unique w (ap_coordinates w sum qf rp).1 xe) (ap_unique w xs xv) dh

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorNormalize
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A nonblank product forces the remaining label to be live.
    Normalize that label and keep the resulting scalar on the product.
    The two readings each admit completion, possibly with different partners. -/
theorem particle_factor_normalize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (unit : ap_value Q e o u u e) (sh : SectionSpan Q e o (fun _ => True) K H')
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (prod : SectionProduct Q e o (fun x a => ap_value Q e o x u a)
      (fun x a => ap_value Q e o x v a) H') :
    ∃ F' G' T' a, (∃ A', PairResolution Q e o F' A') ∧ (∃ B', PairResolution Q e o G' B') ∧
      PowerSpace Q e o K r T' ∧ SectionProduct Q e o F' G' T' ∧
      (¬ SameRow Q a o) ∧ SectionRatio Q e o H' T' a := by
  let read := fun p x z => ap_value Q e o x p z
  have power : ∀ p, PowerSpace Q e o K e (read p) :=
    fun p => (particle_primitive_label w kc two three).mpr ⟨p,fun _ _ => Iff.rfl⟩
  have nv : ¬ SameRow Q v o := by
    intro vo
    obtain ⟨x,z,hz,nz⟩ := live
    have blank := particle_orbit_product_zero w kc two three (power u).1 (power v).1 sh prod x
    have xv := ap_compat w (ap_null w (ra_origin w) x) am_refl (am_rev vo) am_refl
    exact nz (particle_section_single w kc two three sh hz (blank.mpr (.inr xv)))
  obtain ⟨p,b,pp,bv⟩ := particle_product_unit_label w nv
  obtain ⟨a,ra,star,_⟩ := am_star_total w (ad_axis w bv)
  have na : ¬ SameRow Q a o := by
    intro ao
    have po := (am_zero w bv).mpr (.inl ((aq_star_zero w star).mp ao))
    exact am_one_live w ((ah_anisotropic w pp).mpr po)
  have complete : ∀ i, ap_value Q e o i i e → ∃ A', PairResolution Q e o (read i) A' := by
    intro i ii
    obtain ⟨j,frame,_⟩ := frame_complete w ii (am_one_live w)
    exact ⟨read j,(particle_resolution_labels w kc lp).mpr
      ⟨i,j,frame,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩⟩
  obtain ⟨T',pt,norm⟩ := particle_product_make w kc two three (power u) (power p)
  refine ⟨read u,read p,T',a,complete u unit,complete p pp,pt,norm,na,?_⟩
  intro x h z hx tz
  obtain ⟨i,xi,_⟩ := ap_total w x u
  obtain ⟨j,xj,_⟩ := ap_total w x v
  obtain ⟨k,aj,_⟩ := am_total w ra j
  have xk := aq_second w xj star bv aj
  exact aq_comm w (am_compose w (prod x i j h xi xj hx) (aq_comm w aj xj.1)
    (norm x i k z xi xk tz)) ra

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorAll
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A unit zero exists for every quadratic. Move it to the second
    axis, divide there and return both labels by the same motion.
    No factorization or preferred frame is required as input. -/
theorem particle_factor_all (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    ∃ F' G' T' a, (∃ A', PairResolution Q e o F' A') ∧ (∃ B', PairResolution Q e o G' B') ∧
      PowerSpace Q e o K r T' ∧ SectionProduct Q e o F' G' T' ∧
      (¬ SameRow Q a o) ∧ SectionRatio Q e o H' T' a := by
  obtain ⟨p,pp,hp⟩ := particle_product_zero w kc two three ph
  have base := particle_primitive_basis w
  obtain ⟨R',ck,cl,fp⟩ := (particle_primitive_orbit w kc lp base.2.2.1 pp).mpr am_refl
  obtain ⟨U',pu,pull⟩ := particle_space_pull (particle_power_space w kc lp r) ck cl ph
  obtain ⟨z,div⟩ := particle_factor_divide w kc two three pu ((pull f p o fp).mpr hp)
  obtain ⟨u,eu⟩ := ck.total e
  obtain ⟨v,zv⟩ := ck.total z
  have unit := (hs_action_linear w kc lp ck).1 eu eu base.2.1
  refine particle_factor_normalize w kc lp two three (v:=v) unit ph.1 live ?_
  intro x a b c xa xb xc
  obtain ⟨y,yx⟩ := ck.onto x
  exact div y a b c ((particle_primitive_move w kc lp ck eu y x yx a).mpr xa)
    ((particle_primitive_move w kc lp ck zv y x yx b).mpr xb) ((pull y x c yx).mpr xc)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorTransfer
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A section is unchanged by a relation precisely when every
    related pair gives matching rows. -/
theorem particle_factor_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H') :
    SectionMove R' H' H' ↔ ∀ x y i j, R' x y → H' x i → H' y j → SameRow Q i j := by
  constructor
  · exact fun move _ _ _ _ xy hi hj => particle_section_single w kc two three sh ((move xy _).mp hi) hj
  intro same x y xy i
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := (particle_span w kc two three sh y).1
    exact particle_section_rows w kc sh hj (am_rev (same x y i j xy hi hj))
  intro hi
  obtain ⟨j,hj⟩ := (particle_span w kc two three sh x).1
  exact particle_section_rows w kc sh hj (same x y j i xy hj hi)


theorem particle_factor_transfer (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (st : SectionSpan Q e o (fun _ => True) K T')
    (eq : ∀ x y i j p q, H' x i → H' y j → T' x p → T' y q →
      (SameRow Q i j ↔ SameRow Q p q)) :
    SplitMotion Q K H' R' ↔ SplitMotion Q K T' R' := by
  have l := particle_factor_read w kc two three sh (R':=R')
  have r' := particle_factor_read w kc two three st (R':=R')
  constructor
  · rintro ⟨ck,move,back⟩
    refine ⟨ck,r'.mpr ?_,back⟩
    intro x y i j xy ti tj
    obtain ⟨p,hp⟩ := (particle_span w kc two three sh x).1
    obtain ⟨q,hq⟩ := (particle_span w kc two three sh y).1
    exact (eq x y p q i j hp hq ti tj).mp (l.mp move x y p q xy hp hq)
  rintro ⟨ck,move,back⟩
  refine ⟨ck,l.mpr ?_,back⟩
  intro x y i j xy hi hj
  obtain ⟨p,tp⟩ := (particle_span w kc two three st x).1
  obtain ⟨q,tq⟩ := (particle_span w kc two three st y).1
  exact (eq x y i j p q hi hj tp tq).mpr (r'.mp move x y p q xy tp tq)


/-- A nonzero scalar multiplier leaves the exact stabilizer unchanged. -/
theorem particle_factor_multiple (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (st : SectionSpan Q e o (fun _ => True) K T')
    (nz : ¬ SameRow Q a o) (ratio : SectionRatio Q e o H' T' a) :
    ∀ R', SplitMotion Q K H' R' ↔ SplitMotion Q K T' R' :=
  fun _ => particle_factor_transfer w kc two three sh st
    (fun x y i j p q hi hj tp tq => am_cancel w nz (ratio x i p hi tp) (ratio y j q hj tq))


/-- Adding back the origin value changes no motion comparison. -/
theorem particle_factor_translate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (st : SectionSpan Q e o (fun _ => True) K T')
    (shift : ∀ x y z, T' x y → H' x z → IntrinsicSum Q a y z) :
    ∀ R', SplitMotion Q K H' R' ↔ SplitMotion Q K T' R' := by
  intro R'
  refine particle_factor_transfer w kc two three sh st ?_
  intro x y i j p q hi hj tp tq
  have pi := shift x p i tp hi
  have qj := shift y q j tq hj
  exact ⟨(an_group w).cancel pi qj,
    fun pq => (an_group w).single ((ag_rows w am_refl pq am_refl).mp pi) qj⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorCentered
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The third iterate reverses all inputs. Equality at those inputs
    removes both odd orders. The value at the origin was removed
    separately so the sole surviving order is two. -/
theorem particle_factor_centered (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H') (center : H' o o)
    (test : SplitMotion Q K H' R') : PowerSpace Q e o K r H' := by
  have period := particle_factor_period w kc lp two three test
  have ck := test.1
  have move : SectionMove R' H' H' := test.2.1
  refine particle_factor_even w kc two three sh center ?_
  intro x y neg z
  obtain ⟨u,xu⟩ := ck.total x
  obtain ⟨v,uv⟩ := ck.total u
  obtain ⟨i,vi⟩ := ck.total v
  obtain ⟨j,ij⟩ := ck.total i
  obtain ⟨l,jl⟩ := ck.total j
  obtain ⟨m,lm⟩ := ck.total l
  have xi := (period x u v i j l m xu uv vi ij jl lm).1
  have vy := ck.respects am_refl ((hs_point_rows w kc lp i y).2.mp (an_unique w xi neg)) vi
  exact (move xu z).trans ((move uv z).trans (move vy z))


/-- Recover both primitive readings from a single live centered
    section. The input here includes neither an order nor a product. -/
theorem particle_factor_recover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (center : H' o o) (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    (∃ R', SplitMotion Q K H' R') ↔ ∃ F' G' T' a, PairResolution Q e o F' G' ∧ PowerSpace Q e o K r T' ∧
      SectionProduct Q e o F' G' T' ∧ (¬ SameRow Q a o) ∧ SectionRatio Q e o H' T' a := by
  constructor
  · rintro ⟨R',test⟩
    have ph := particle_factor_centered w kc lp two three sh center test
    obtain ⟨F',G',T',a,lf,lg,pt,prod,nz,ratio⟩ := particle_factor_all w kc lp two three ph live
    have pass := (particle_factor_multiple w kc two three sh pt.1 nz ratio R').mp test
    exact ⟨F',G',T',a,(particle_factor_iff w kc lp two three lf lg pt.1 prod).mp
      ⟨R',pass⟩,pt,prod,nz,ratio⟩
  rintro ⟨F',G',T',a,pair,pt,prod,nz,ratio⟩
  obtain ⟨u,v,ph⟩ := sixth_pair w
  obtain ⟨R',_,test,_⟩ := particle_factor_complete w kc lp two three pair pt.1 prod ph
  exact ⟨R',(particle_factor_multiple w kc two three sh pt.1 nz ratio R').mpr test⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorAgreement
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- On a centered, live section the existence of a displacement
    symmetry, stability under every partner reversal and the central
    thermal projection describe the same class of readings. -/
theorem particle_factor_agreement (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (center : H' o o) (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    ((∃ R', SplitMotion Q K H' R') ↔ KeepsPartnerLine Q e o K L H') ∧
    ((∃ R', SplitMotion Q K H' R') ↔ PowerSpace Q e o K r H' ∧ FrameZeros Q e o H') ∧
    ((∃ R', SplitMotion Q K H' R') ↔ ∃ n S', rc_count Q e o n ∧ ShellProjection Q e o r n ∧ IntrinsicSum Q n n r ∧
        PowerSpace Q e o K r S' ∧ (∃ x z, S' x z ∧ ¬ SameRow Q z o) ∧
        AxisWeight Q e o K L n S' ∧ SharedRay Q e o K L S' H') := by
  have geometry : (∃ R', SplitMotion Q K H' R') ↔ PowerSpace Q e o K r H' ∧ FrameZeros Q e o H' := by
    constructor
    · rintro ⟨R',test⟩
      have ph := particle_factor_centered w kc lp two three sh center test
      obtain ⟨F',G',T',a,pair,pt,prod,nz,ratio⟩ :=
        (particle_factor_recover w kc lp two three sh center live).mp ⟨R',test⟩
      have frames := (particle_product_line w kc lp two three four ⟨_,pair⟩
        ⟨_,particle_factor_flip w kc lp pair⟩ pt prod).2.2.1.mpr pair
      obtain ⟨u,v,frame,tu,tv⟩ := frames
      have blank : ∀ x, T' x o → H' x o := by
        intro x tx
        obtain ⟨z,hz⟩ := (particle_span w kc two three sh x).1
        rcases (am_zero w (ratio x z o hz tx)).mp am_refl with ao|zo
        · exact False.elim (nz ao)
        exact particle_section_rows w kc sh hz zo
      exact ⟨ph,u,v,frame,blank u tu,blank v tv⟩
    rintro ⟨ph,zeros⟩
    obtain ⟨F',G',T',a,pair,pt,prod,nz,ratio⟩ :=
      (particle_product_recover w kc lp two three four ph live).mp zeros
    obtain ⟨u,v,six⟩ := sixth_pair w
    obtain ⟨R',_,test,_⟩ := particle_factor_complete w kc lp two three pair pt.1 prod six
    exact ⟨R',(particle_factor_multiple w kc two three pt.1 sh nz ratio R').mp test⟩
  refine ⟨geometry.trans ?_,geometry,geometry.trans ?_⟩
  · constructor
    · rintro ⟨ph,zeros⟩
      obtain ⟨R',rev,cells⟩ := particle_reverse_exists w kc lp
      obtain ⟨S',ss,partner⟩ := particle_partner_span w kc lp rev sh
      have test := (particle_product_reverse w kc lp two three four ph live rev cells ss partner).1
      exact (particle_pair_keep w kc lp two three ph live rev cells ss partner).mp (test.mp zeros).2
    intro keep
    rcases particle_product_even w kc lp two three four sh live keep with flat|found
    · obtain ⟨x,z,hx,nz⟩ := live
      obtain ⟨_,_,read⟩ := (particle_block_complete w kc two three sh).1 flat.2
      exact False.elim (nz (am_trans (am_rev (read x z hx)) (read o o center)))
    exact found
  constructor
  · rintro ⟨ph,zeros⟩
    exact (particle_product_thermal w kc lp two three four ph live).mp zeros
  rintro ⟨n,S',count,shell,half,ps,ls,weight,ray⟩
  have ph := particle_orbit_power w kc lp two three ps sh ray
  exact ⟨ph,(particle_product_thermal w kc lp two three four ph live).mpr
    ⟨n,S',count,shell,half,ps,ls,weight,ray⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorExamples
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Keep one factor fixed. A square, the complete product, and an
    oblique product lie at the same order. Only the middle product
    passes the displacement test. -/
theorem particle_factor_examples (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∃ F' G' U' A' B' C', PairResolution Q e o F' G' ∧
      (∃ V', PairResolution Q e o U' V') ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o F' U' C' ∧
      ResolvedLine Q e o K L A' ∧ ResolvedLine Q e o K L B' ∧ (¬ ResolvedLine Q e o K L C') ∧
      (∃ x z, C' x z ∧ ¬ SameRow Q z o) ∧ (¬ ∃ a, SectionRatio Q e o F' U' a) ∧
      (¬ ∃ R', SplitMotion Q K A' R') ∧ (∃ R', SplitMotion Q K B' R') ∧ ¬ ∃ R', SplitMotion Q K C' R' := by
  obtain ⟨F',G',U',A',B',C',fg,gf,tilt,pa,pb,pc,ff,prod,fu,ra,no,rb,_,live,sep,bad,rc⟩ :=
    particle_product_witness w kc lp two three four
  have left : ∃ S', PairResolution Q e o F' S' := ⟨G',fg⟩
  have square := particle_factor_iff w kc lp two three left left pa.1 ff
  have good := particle_factor_iff w kc lp two three left ⟨F',gf⟩ pb.1 prod
  have oblique := particle_factor_iff w kc lp two three left tilt pc.1 fu
  have frame := (particle_product_line w kc lp two three four left left pa ff).2.2.1
  exact ⟨F',G',U',A',B',C',fg,tilt,pa,pb,pc,ff,prod,fu,ra,rb,rc,live,sep,
    fun test => no (frame.mpr (square.mp test)),good.mpr fg,fun test => bad (oblique.mp test)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorVariable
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Remove only the observed origin value. Every nonconstant section
    admitting a split has exactly two such motions. Constants retain
    any complementary motion. -/
theorem particle_factor_variable (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sh : SectionSpan Q e o (fun _ => True) K H') :
    ∃ c J', H' o c ∧ SectionSpan Q e o (fun _ => True) K J' ∧ J' o o ∧
      (∀ x y z, J' x y → H' x z → IntrinsicSum Q c y z) ∧
      (∀ R', SplitMotion Q K H' R' ↔ SplitMotion Q K J' R') ∧
      ((∃ x z, H' x z ∧ ¬ SameRow Q z c) ↔ ∃ x z, J' x z ∧ ¬ SameRow Q z o) ∧
      ((∀ x z, H' x z → SameRow Q z c) → ∃ R', SplitMotion Q K H' R') ∧
      ((∃ x z, H' x z ∧ ¬ SameRow Q z c) →
        ((∃ R', SplitMotion Q K H' R') ↔ KeepsPartnerLine Q e o K L J') ∧
        ((∃ R', SplitMotion Q K H' R') ↔ ∃ F' G' T' a, PairResolution Q e o F' G' ∧ PowerSpace Q e o K r T' ∧
          SectionProduct Q e o F' G' T' ∧ (¬ SameRow Q a o) ∧ SectionRatio Q e o J' T' a) ∧
        ((∃ R', SplitMotion Q K H' R') → ∃ R' S',
          SplitMotion Q K H' R' ∧ SplitMotion Q K H' S' ∧ (¬ Equivalent R' S') ∧
          (∀ x y, R' x y ↔ S' y x) ∧
          ∀ Z', SplitMotion Q K H' Z' → Equivalent Z' R' ∨ Equivalent Z' S')) := by
  obtain ⟨c,J',hc,sj,center,shift,_⟩ := particle_square_center w kc two three sh
  have same := particle_factor_translate w kc two three sh sj shift
  have live : (∃ x z, H' x z ∧ ¬ SameRow Q z c) ↔ ∃ x z, J' x z ∧ ¬ SameRow Q z o := by
    constructor
    · rintro ⟨x,z,hz,nz⟩
      obtain ⟨p,jp⟩ := (particle_span w kc two three sj x).1
      exact ⟨x,p,jp,fun po => nz (am_rev ((rc_add_zero w po).mp (shift x p z jp hz)))⟩
    rintro ⟨x,z,jz,nz⟩
    obtain ⟨p,hp⟩ := (particle_span w kc two three sh x).1
    exact ⟨x,p,hp,fun pc => nz ((an_group w).cancel (shift x z p jz hp)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) c).2 pc)⟩
  refine ⟨c,J',hc,sj,center,shift,same,live,?_,?_⟩
  · intro constant
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨R',ck,_,back⟩,_⟩ :=
      particle_factor_examples w kc lp two three four
    exact ⟨R',ck,(particle_factor_read w kc two three sh).mpr
      (fun x y i j _ hi hj => am_trans (constant x i hi) (am_rev (constant y j hj))),back⟩
  intro varied
  have lj := live.mp varied
  have pass : (∃ R', SplitMotion Q K H' R') ↔ ∃ R', SplitMotion Q K J' R' :=
    ⟨fun ⟨R',h⟩ => ⟨R',(same R').mp h⟩,fun ⟨R',h⟩ => ⟨R',(same R').mpr h⟩⟩
  have read := pass.trans (particle_factor_recover w kc lp two three sj center lj)
  refine ⟨pass.trans (particle_factor_agreement w kc lp two three four sj center lj).1,read,?_⟩
  intro split
  obtain ⟨F',G',T',a,pair,pt,prod,nz,ratio⟩ := read.mp split
  have test := fun R' => (same R').trans (particle_factor_multiple w kc two three sj pt.1 nz ratio R')
  obtain ⟨u,v,six⟩ := sixth_pair w
  obtain ⟨R',S',ok,ok',_,_,_,inv,apart,_,_,_,_,all⟩ :=
    particle_factor_complete w kc lp two three pair pt.1 prod six
  exact ⟨R',S',(test R').mpr ok,(test S').mpr ok',apart,inv,
    fun Z' hz => all Z' ((test Z').mp hz)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorGap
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The phase difference has norm three. Compare the two unit
    phases, their unit sum and their difference by the same
    parallelogram identity used in diagonal recovery. -/
theorem particle_factor_gap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : SixthPair Q e o a b) :
    ∃ d, IntrinsicSum Q b d a ∧ NormAt Q e o d t ∧
      (∃ k q s z y, IntrinsicSum Q e t k ∧ hs_read Q e o true e d e o q s ∧
        IntrinsicSum Q q s e ∧ am_mul Q e o k s e ∧ am_mul Q e o k q t ∧
        K d d z ∧ rball Q e o y ∧ ap_value Q e o y y q ∧ L y y z) ∧
      ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
        (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R := by
  obtain ⟨star,line,_⟩ := particle_factor_six w pair
  have law := an_group w
  obtain ⟨d,bd⟩ := law.reversible.onto b a
  have ra := ad_axis w pair.2.2
  have rd := az_diff_axis w pair.1 ra bd
  obtain ⟨m,nd⟩ := scalar_norm w rd
  obtain ⟨k,bk⟩ := law.reversible.onto b o
  have ak := ro_back w (an_swap w bd) bk
  have na : NormAt Q e o a e := ⟨b,star,pair.2.2⟩
  have nb : NormAt Q e o b e := ⟨a,am_star_rev w star,am_reverse w pair.2.2⟩
  obtain ⟨c,rc,cm⟩ := particle_diagonal_even_axis w bk pair.2.1 ak na nb
    ⟨e,am_star_one,am_one_left⟩ nd two
  obtain ⟨n,four⟩ := law.reversible.toProbeSum.total t e
  have dbl := az_rotate w three two four
  have mt := law.cancel (defect_assoc w rc cm dbl) (an_swap w four) am_refl
  obtain ⟨I,F,l,index,_,graph⟩ := graph_line_witness w kc lp ra pair.2.1 bd line
  obtain ⟨h,dh,prod⟩ := nd
  have norm : NormAt Q e o d t := ⟨h,dh,am_move w prod am_refl am_refl mt⟩
  obtain ⟨z,cell,_⟩ := (compact_entries w kc).2.2 d
  obtain ⟨j,_,_,_,u,q,s,_,y,_,_,_,dd,ej,_,read,qs,us,uq,_,_,_,_,ball,yq,hit,_⟩ :=
    particle_reversal w kc lp two three cell
  have jt := ap_unique w dd (norm_pair_axis w norm)
  exact ⟨d,bd,norm,⟨u,q,s,z,y,(ag_rows w am_refl jt am_refl).mp ej,read,qs,us,
    am_move w uq am_refl am_refl jt,cell,ball,yq,hit⟩,X,I,F,_,index,graph⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorCritical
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- For an arbitrary unit multiplier the motion test is equivalent
    to the internal critical comparison. Neither a null witness nor
    a prior restriction on the real part is supplied. -/
theorem particle_factor_critical (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (sh : SectionSpan Q e o (fun _ => True) K H') (prod : SectionProduct Q e o F' G' H')
    (star : am_star Q e o a b) (ab : am_mul Q e o a b e) :
    ((∃ R', SplitMotion Q K H' R' ∧ MotionGain Q e o R' F' a) ↔ Critical Q e o a) ∧
      (Critical Q e o a ↔ SixthPair Q e o a b) ∧
      ∃ c d, IntrinsicSum Q a c e ∧ IntrinsicSum Q c d a ∧
        ((∃ R', SplitMotion Q K H' R' ∧ MotionGain Q e o R' F' a) ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R) := by
  have ra := ad_axis w ab
  have phase : Critical Q e o a ↔ SixthPair Q e o a b := by
    constructor
    · rintro ⟨u,au,sum⟩
      exact ⟨ad_axis w (am_reverse w ab),
        (ag_rows w am_refl (am_star_congr w au star am_refl) am_refl).mp sum,ab⟩
    exact fun ph => ⟨b,star,ph.2.1⟩
  have iff' : (∃ R', SplitMotion Q K H' R' ∧ MotionGain Q e o R' F' a) ↔ Critical Q e o a := by
    constructor
    · rintro ⟨R',⟨ck,_,S',dk,back⟩,gain⟩
      obtain ⟨u,_,basis,first,_⟩ := (particle_resolution_labels w kc lp).mp pair
      have fs := particle_factor_reciprocal w (particle_factor_inverse w kc lp ck dk back) ab gain
      exact ⟨b,star,particle_factor_trace w basis.2.1 first ck dk back ab gain fs⟩
    intro line
    obtain ⟨R',_,test,_,_,_,_,_,_,gain,_⟩ :=
      particle_factor_complete w kc lp two three pair sh prod (phase.mp line)
    exact ⟨R',test,gain⟩
  obtain ⟨c,ac⟩ := (an_group w).reversible.onto a e
  obtain ⟨d,cd⟩ := (an_group w).reversible.onto c a
  refine ⟨iff',phase,c,d,ac,cd,iff'.trans ?_⟩
  constructor
  · intro line
    obtain ⟨I,F,l,index,_,graph⟩ := graph_line_witness w kc lp ra ac cd line
    exact ⟨X,I,F,_,index,graph⟩
  rintro ⟨_,_,_,_,index,graph⟩
  exact graph_null_line w kc lp ra ac cd index graph

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorCases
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- There is a unique product table, whether or not the two inputs
    are jointly complete. Its displacement test recovers exactly
    the earlier diagonal and full comparison tests. -/
theorem particle_factor_cases (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (left : ∃ A', PairResolution Q e o F' A')
    (right : ∃ B', PairResolution Q e o G' B') :
    ∃ H', PowerSpace Q e o K r H' ∧ SectionProduct Q e o F' G' H' ∧
      (∀ T', SectionSpan Q e o (fun _ => True) K T' → SectionProduct Q e o F' G' T' → Equivalent H' T') ∧
      ((∃ R', SplitMotion Q K H' R') ↔ PairResolution Q e o F' G') ∧
      ((∃ R', SplitMotion Q K H' R') ↔ DiagonalPair Q e o F' G') ∧
      ∀ A' B', (∃ C', PairResolution Q e o A' C') → (∃ D', PairResolution Q e o B' D') →
        (SectionProduct Q e o A' B' H' ↔
          (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
            SectionRatio Q e o F' A' a ∧ SectionRatio Q e o G' B' b) ∨
          (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
            SectionRatio Q e o F' B' a ∧ SectionRatio Q e o G' A' b)) := by
  have linear : ∀ F', (∃ A', PairResolution Q e o F' A') → PowerSpace Q e o K e F' := by
    rintro U' ⟨_,pair⟩
    obtain ⟨u,_,_,label,_⟩ := (particle_resolution_labels w kc lp).mp pair
    exact (particle_primitive_label w kc two three).mpr ⟨u,label⟩
  have pf := linear F' left
  have pg := linear G' right
  obtain ⟨H',ph,prod,uniq⟩ := particle_product_unique w kc two three pf pg
  have hit := particle_factor_iff w kc lp two three left right ph.1 prod
  have eq := particle_diagonal_exact w kc lp two three (F':=F') (G':=G')
  refine ⟨H',ph,prod,uniq,hit,hit.trans ⟨fun pair => (eq.mp pair).2.2,
    fun diag => eq.mpr ⟨pf.1,pg.1,diag⟩⟩,?_⟩
  intro A' B' ca cb
  exact particle_factor_class w kc lp left right (fun x => (particle_span w kc two three ph.1 x).1)
    prod ca cb

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleFactorReturn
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Test the stabilizer of a compact reading using complementary
    motions of the original table. Recover the factors, both motions
    and their critical phases from the locked input. -/
theorem particle_factor_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t s,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ am_mul Q e o t t s ∧
      (∀ i j, ProjectionCensus Q e o r i j ↔ SameRow Q i t ∧ SameRow Q j s) ∧
      (∀ c, ReportRectangle Q e o r r c ↔ SameRow Q c s) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      (∀ a b, SixthPair Q e o a b →
        am_star Q e o a b ∧ Critical Q e o a ∧ Critical Q e o b ∧ (¬ SameRow Q a b) ∧
        (∀ c d, SixthPair Q e o c d →
          (SameRow Q c a ∧ SameRow Q d b) ∨ (SameRow Q c b ∧ SameRow Q d a)) ∧
        ∃ d, IntrinsicSum Q b d a ∧ NormAt Q e o d t ∧
          (∃ k q s z y, IntrinsicSum Q e t k ∧ hs_read Q e o true e d e o q s ∧
            IntrinsicSum Q q s e ∧ am_mul Q e o k s e ∧ am_mul Q e o k q t ∧
            K d d z ∧ rball Q e o y ∧ ap_value Q e o y y q ∧ L y y z) ∧
          ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R) ∧
      (∀ H' R', SplitMotion Q K H' R' →
        ∀ x y z i j l m, R' x y → R' y z → R' z i → R' i j → R' j l → R' l m →
          IntrinsicSum Q x i o ∧ SameRow Q x m ∧
            ((¬ SameRow Q x o) → (¬ SameRow Q x y) ∧ (¬ SameRow Q x z) ∧
              (¬ SameRow Q x i) ∧ (¬ SameRow Q x j) ∧ ¬ SameRow Q x l)) ∧
      (∃ F' G' U' A' B' C', PairResolution Q e o F' G' ∧
        (∃ V', PairResolution Q e o U' V') ∧
        PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧ PowerSpace Q e o K r C' ∧
        SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o F' U' C' ∧
        ResolvedLine Q e o K L A' ∧ ResolvedLine Q e o K L B' ∧ (¬ ResolvedLine Q e o K L C') ∧
        (∃ x z, C' x z ∧ ¬ SameRow Q z o) ∧ (¬ ∃ a, SectionRatio Q e o F' U' a) ∧
        (¬ ∃ R', SplitMotion Q K A' R') ∧ (∃ R', SplitMotion Q K B' R') ∧ ¬ ∃ R', SplitMotion Q K C' R') ∧
      (∀ F' G', (∃ A', PairResolution Q e o F' A') → (∃ B', PairResolution Q e o G' B') →
        ∃ H', PowerSpace Q e o K r H' ∧ SectionProduct Q e o F' G' H' ∧
          (∀ T', SectionSpan Q e o (fun _ => True) K T' → SectionProduct Q e o F' G' T' → Equivalent H' T') ∧
          ((∃ R', SplitMotion Q K H' R') ↔ PairResolution Q e o F' G') ∧
          ((∃ R', SplitMotion Q K H' R') ↔ DiagonalPair Q e o F' G') ∧
          ∀ A' B', (∃ C', PairResolution Q e o A' C') → (∃ D', PairResolution Q e o B' D') →
            (SectionProduct Q e o A' B' H' ↔
              (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
                SectionRatio Q e o F' A' a ∧ SectionRatio Q e o G' B' b) ∨
              (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
                SectionRatio Q e o F' B' a ∧ SectionRatio Q e o G' A' b))) ∧
      (∀ F' G' H', PairResolution Q e o F' G' → SectionSpan Q e o (fun _ => True) K H' →
        SectionProduct Q e o F' G' H' →
        (∀ a b, SixthPair Q e o a b →
          ∃ R' S', SplitMotion Q K H' R' ∧ SplitMotion Q K H' S' ∧
            TableAction L R' ∧ TableAction L S' ∧
            (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
            (∀ x y, R' x y ↔ S' y x) ∧ (¬ Equivalent R' S') ∧
            MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
            MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
            ∀ T', SplitMotion Q K H' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
        ∀ a b, am_star Q e o a b → am_mul Q e o a b e →
          ((∃ R', SplitMotion Q K H' R' ∧ MotionGain Q e o R' F' a) ↔ Critical Q e o a) ∧
            (Critical Q e o a ↔ SixthPair Q e o a b) ∧
            ∃ c d, IntrinsicSum Q a c e ∧ IntrinsicSum Q c d a ∧
              ((∃ R', SplitMotion Q K H' R' ∧ MotionGain Q e o R' F' a) ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
                  (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∀ H', PowerSpace Q e o K r H' → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
        ∃ F' G' T' a, (∃ A', PairResolution Q e o F' A') ∧ (∃ B', PairResolution Q e o G' B') ∧
          PowerSpace Q e o K r T' ∧ SectionProduct Q e o F' G' T' ∧
          (¬ SameRow Q a o) ∧ SectionRatio Q e o H' T' a) ∧
      (∀ H', SectionSpan Q e o (fun _ => True) K H' → H' o o → (∃ x z, H' x z ∧ ¬ SameRow Q z o) →
        ((∃ R', SplitMotion Q K H' R') ↔ KeepsPartnerLine Q e o K L H') ∧
        ((∃ R', SplitMotion Q K H' R') ↔ PowerSpace Q e o K r H' ∧ FrameZeros Q e o H') ∧
        ((∃ R', SplitMotion Q K H' R') ↔ ∃ n S', rc_count Q e o n ∧ ShellProjection Q e o r n ∧ IntrinsicSum Q n n r ∧
            PowerSpace Q e o K r S' ∧ (∃ x z, S' x z ∧ ¬ SameRow Q z o) ∧
            AxisWeight Q e o K L n S' ∧ SharedRay Q e o K L S' H')) ∧
      ∀ H', SectionSpan Q e o (fun _ => True) K H' →
        ∃ c J', H' o c ∧ SectionSpan Q e o (fun _ => True) K J' ∧ J' o o ∧
          (∀ x y z, J' x y → H' x z → IntrinsicSum Q c y z) ∧
          (∀ R', SplitMotion Q K H' R' ↔ SplitMotion Q K J' R') ∧
          ((∃ x z, H' x z ∧ ¬ SameRow Q z c) ↔ ∃ x z, J' x z ∧ ¬ SameRow Q z o) ∧
          ((∀ x z, H' x z → SameRow Q z c) → ∃ R', SplitMotion Q K H' R') ∧
          ((∃ x z, H' x z ∧ ¬ SameRow Q z c) →
            ((∃ R', SplitMotion Q K H' R') ↔ KeepsPartnerLine Q e o K L J') ∧
            ((∃ R', SplitMotion Q K H' R') ↔ ∃ F' G' T' a, PairResolution Q e o F' G' ∧ PowerSpace Q e o K r T' ∧
              SectionProduct Q e o F' G' T' ∧ (¬ SameRow Q a o) ∧ SectionRatio Q e o J' T' a) ∧
            ((∃ R', SplitMotion Q K H' R') → ∃ R' S',
              SplitMotion Q K H' R' ∧ SplitMotion Q K H' S' ∧ (¬ Equivalent R' S') ∧
              (∀ x y, R' x y ↔ S' y x) ∧
              ∀ Z', SplitMotion Q K H' Z' → Equivalent Z' R' ∨ Equivalent Z' S'))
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
  have ct := rc_succ (rc_succ (count_one w) two) three
  have cr := rc_succ (count_one w) two
  obtain ⟨s,tt,_⟩ := am_total w (am_star_axis w (rc_self w ct)) t
  refine ⟨r,t,s,two,three,tt,
    (fun _ _ => thermal_census_shape w cr (an_swap w three) tt),
    (fun _ => particle_rectangle w cr cr three three tt),sixth_pair w,?_,
    (fun _ _ => particle_factor_period w kc lp two three),
    particle_factor_examples w kc lp two three four,
    (fun _ _ => particle_factor_cases w kc lp two three),?_,
    (fun _ => particle_factor_all w kc lp two three),
    (fun _ => particle_factor_agreement w kc lp two three four),
    (fun _ => particle_factor_variable w kc lp two three four)⟩
  · intro a b pair
    obtain ⟨star,ca,cb,diff,all⟩ := particle_factor_six w pair
    exact ⟨star,ca,cb,diff,all,particle_factor_gap w kc lp two three pair⟩
  intro F' G' H' pair sh prod
  exact ⟨fun _ _ => particle_factor_complete w kc lp two three pair sh prod,
    fun _ _ => particle_factor_critical w kc lp two three pair sh prod⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceRead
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Evaluate a section at the two images of the same point.
    The sum uses no choice between the two motions. -/
def TraceGain (Q : X → X → Prop) (e o : X) (R' S' F' : X → X → Prop) (h : X) : Prop :=
  ∀ x y z a b c d, R' x y → S' x z → F' x a → F' y b → F' z c →
    IntrinsicSum Q b c d → am_mul Q e o h a d

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceCancel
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The sum and its trace determine both readings when the gains
    differ. Multiplying the original sum by the second gain leaves
    the same remainder in both traces. Only the difference of the
    gains needs to be live. -/
theorem particle_trace_cancel_rows (w : rw_marked Q e o f M D₀ P)
    (diff : ¬ SameRow Q k l)
    (a1 : am_mul Q e o k a A) (b1 : am_mul Q e o l b B)
    (a2 : am_mul Q e o k c C) (b2 : am_mul Q e o l d D)
    (sum1 : IntrinsicSum Q a b x) (sum2 : IntrinsicSum Q c d u)
    (obs1 : IntrinsicSum Q A B y) (obs2 : IntrinsicSum Q C D v)
    (xu : SameRow Q x u) (yv : SameRow Q y v) :
    SameRow Q a c ∧ SameRow Q b d := by
  have law := an_group w
  obtain ⟨p,lp⟩ := law.reversible.onto l k
  have np : ¬ SameRow Q p o := fun po => diff (am_rev ((rc_add_zero w po).mp lp))
  have rl := ad_axis w b1
  have rp := az_diff_axis w rl (ad_axis w a1) lp
  obtain ⟨i,pa,_⟩ := am_total w rp a
  obtain ⟨j,pc,_⟩ := am_total w rp c
  obtain ⟨m,la,_⟩ := am_total w rl a
  obtain ⟨n,lc,_⟩ := am_total w rl c
  obtain ⟨s,lx,_⟩ := am_total w rl x
  have cd := (ag_rows w am_refl am_refl xu).mpr sum2
  have left := az_rotate w (ad_right w law (an_swap w lp) pa la a1)
    (ag_distrib w sum1 la b1 lx) obs1
  have right := az_rotate w (ad_right w law (an_swap w lp) pc lc a2)
    (ag_distrib w cd lc b2 lx) obs2
  have ij := law.cancel (an_swap w left) (an_swap w right) yv
  have ac := (am_cancel w np pa pc).mpr ij
  exact ⟨ac,law.cancel ((ag_rows w ac am_refl am_refl).mp sum1) sum2 xu⟩


theorem particle_trace_cancel (w : rw_marked Q e o f M D₀ P)
    (diff : ¬ SameRow Q k l)
    (a1 : am_mul Q e o k a A) (b1 : am_mul Q e o l b B)
    (a2 : am_mul Q e o k c C) (b2 : am_mul Q e o l d D)
    (sum1 : IntrinsicSum Q a b x) (sum2 : IntrinsicSum Q c d x)
    (obs1 : IntrinsicSum Q A B y) (obs2 : IntrinsicSum Q C D y) :
    SameRow Q a c ∧ SameRow Q b d :=
  particle_trace_cancel_rows w diff a1 b1 a2 b2 sum1 sum2 obs1 obs2 am_refl am_refl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceAverage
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- An involutive multiplier undoes its own action. -/
theorem particle_trace_undo (w : rw_marked Q e o f M D₀ P)
    (sq : am_mul Q e o d d e) (ax : am_mul Q e o d a x) : am_mul Q e o d x a := by
  obtain ⟨b,xb,_⟩ := am_total w (ad_axis w sq) x
  exact am_move w xb am_refl am_refl
    (am_congr w (am_compose w sq ax xb) am_one_left am_refl am_refl)


/-- The three readings are taken at x and both its neighbors.
    Divide their signed sum by the same three recovered from the unit. -/
theorem particle_trace_average (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S')
    (sq : am_mul Q e o d d e) (sf : SectionSpan Q e o (fun _ => True) K F') :
    ∃ A', SectionSpan Q e o (fun _ => True) K A' ∧
      ∀ x y z a b c i, R' x y → S' x z → F' x a → F' y b → F' z c → A' x i →
        ∃ u v k j, am_mul Q e o d a u ∧ IntrinsicSum Q b c v ∧ IntrinsicSum Q u v k ∧
          am_mul Q e o d i j ∧ am_mul Q e o t j k := by
  have rd := ad_axis w sq
  have cr := rc_succ (count_one w) two
  obtain ⟨p,rp,_,_,tp,_⟩ := am_inverse w
    (am_star_axis w (rc_self w (rc_succ cr three))) (roc_live w cr three)
  obtain ⟨B',sb,br⟩ := section_image (B:=fun _ => True)
    (hs_action_reverse ck) (fun _ => Iff.rfl) sf
  obtain ⟨C',sc,cs⟩ := section_image (B:=fun _ => True)
    (hs_action_reverse dk) (fun _ => Iff.rfl) sf
  let H' := SectionAdd Q (SectionScale Q e o d F') (SectionAdd Q B' C')
  let A' := SectionScale Q e o d (SectionScale Q e o p H')
  have sa : SectionSpan Q e o (fun _ => True) K A' := by
    intro W col mul add eq
    exact mul d _ rd (mul p _ rp (add _ _ (mul d _ rd (sf W col mul add eq))
      (add _ _ (sb W col mul add eq) (sc W col mul add eq))))
  refine ⟨A',sa,?_⟩
  intro x y z a b c i xy xz fa fb fc ai
  obtain ⟨u,da,_⟩ := am_total w rd a
  obtain ⟨v,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  obtain ⟨k,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  have hk : H' x k := ⟨u,v,⟨a,fa,da⟩,⟨b,c,(br (x:=y) (y:=x) xy b).mp fb,
    (cs (x:=z) (y:=x) xz c).mp fc,bc⟩,uv⟩
  obtain ⟨j,pk,_⟩ := am_total w rp k
  obtain ⟨l,dj,_⟩ := am_total w rd j
  obtain ⟨m,tj,_⟩ := am_total w (ad_axis w tp) j
  have li := particle_section_single w kc two three sa ⟨j,⟨k,hk,pk⟩,dj⟩ ai
  exact ⟨u,v,k,j,da,bc,uv,particle_trace_undo w sq (am_move w dj am_refl am_refl li),
    am_move w tj am_refl am_refl
      (am_congr w (am_compose w tp pk tj) am_one_left am_refl am_refl)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceStep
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Interchange scalar actions before evaluating their product. -/
theorem particle_trace_commute (w : rw_marked Q e o f M D₀ P)
    (xa : am_mul Q e o a x i) (xb : am_mul Q e o b x j)
    (ib : am_mul Q e o b i k) : am_mul Q e o a j k := by
  obtain ⟨c,ab,_⟩ := am_total w (ad_axis w xa) b
  obtain ⟨l,ja,_⟩ := am_total w (ad_axis w xa) j
  exact am_move w ja am_refl am_refl (am_congr w (am_compose w ab xb ja)
    (am_compose w (aq_comm w ab (ad_axis w xb)) xa ib) am_refl am_refl)


/-- At the next point, one neighbor is the old point, the other the
    negative of its opposite neighbor. The signed sum is multiplied by d. -/
theorem particle_trace_step (w : rw_marked Q e o f M D₀ P)
    (sq : am_mul Q e o d d e) (nt : ¬ SameRow Q t o)
    (da : am_mul Q e o d a u) (bc : IntrinsicSum Q b c v) (uv : IntrinsicSum Q u v k)
    (di : am_mul Q e o d i j) (tj : am_mul Q e o t j k)
    (db : am_mul Q e o d b U) (dc : am_mul Q e o d c C)
    (ca : IntrinsicSum Q C a V) (UV : IntrinsicSum Q U V N)
    (dI : am_mul Q e o d I J) (tJ : am_mul Q e o t J N) :
    am_mul Q e o d i I := by
  obtain ⟨p,dv,_⟩ := am_total w (ad_axis w sq) v
  obtain ⟨q,dk,_⟩ := am_total w (ad_axis w sq) k
  have pa := defect_assoc w (ag_distrib w bc db dc dv) ca UV
  have aq := ag_distrib w uv (particle_trace_undo w sq da) dv dk
  have dK := am_move w dk am_refl am_refl ((an_group w).single aq (an_swap w pa))
  have ti := particle_trace_commute w tj (particle_trace_undo w sq di) dK
  exact am_move w (particle_trace_undo w sq dI)
    am_refl (am_rev ((am_cancel w nt ti tJ).mpr am_refl)) am_refl


theorem particle_trace_move (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (neg : IntrinsicSum Q e g o) (sq : am_mul Q e o d d e)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (par : SectionGain Q e o F' g d)
    (avg : ∀ x y z a b c i, R' x y → S' x z → F' x a → F' y b → F' z c → A' x i →
        ∃ u v k j, am_mul Q e o d a u ∧ IntrinsicSum Q b c v ∧ IntrinsicSum Q u v k ∧
          am_mul Q e o d i j ∧ am_mul Q e o t j k) :
    MotionGain Q e o R' A' d ∧ MotionGain Q e o S' A' d := by
  have nt := roc_live w (rc_succ (count_one w) two) three
  constructor
  · intro x y i I xy ai aI
    obtain ⟨z,xz⟩ := dk.total x
    obtain ⟨p,yp⟩ := ck.total y
    have cyc : ∀ x y z, R' x y → R' y z → IntrinsicSum Q x z y :=
      fun x y z xy yz => an_swap w (back y z x yz ((inv x y).mp xy))
    have zp := particle_factor_three w cyc ((inv z x).mpr xz) xy yp
    obtain ⟨a,fa⟩ := (particle_span w kc two three sf x).1
    obtain ⟨b,fb⟩ := (particle_span w kc two three sf y).1
    obtain ⟨c,fc⟩ := (particle_span w kc two three sf z).1
    obtain ⟨C,dc,fp⟩ := par z p c ((an_left w neg).mpr zp) fc
    obtain ⟨_,_,_,_,da,bc,uv,di,tj⟩ := avg x y z a b c i xy xz fa fb fc ai
    obtain ⟨_,_,_,_,db,ca,UV,dI,tJ⟩ := avg y p x b C a I yp ((inv x y).mp xy) fb fp fa aI
    exact particle_trace_step w sq nt da bc uv di tj db dc ca UV dI tJ
  intro x z i I xz ai aI
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨p,zp⟩ := dk.total z
  have cyc : ∀ x y z, S' x y → S' y z → IntrinsicSum Q x z y :=
    fun x y z xy yz => back y x z ((inv y x).mpr xy) yz
  have yp := particle_factor_three w cyc ((inv x y).mp xy) xz zp
  obtain ⟨a,fa⟩ := (particle_span w kc two three sf x).1
  obtain ⟨b,fb⟩ := (particle_span w kc two three sf z).1
  obtain ⟨c,fc⟩ := (particle_span w kc two three sf y).1
  obtain ⟨C,dc,fp⟩ := par y p c ((an_left w neg).mpr yp) fc
  obtain ⟨_,_,_,_,da,cb,uv,di,tj⟩ := avg x y z a c b i xy xz fa fc fb ai
  obtain ⟨_,_,_,_,db,ac,UV,dI,tJ⟩ := avg z x p b a C I ((inv z x).mpr xz) zp fb fa fp aI
  exact particle_trace_step w sq nt da (an_swap w cb) uv di tj db dc (an_swap w ac) UV dI tJ

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceChoice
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A live sum with a single trace gain takes that gain from one of
    its two components. Read the trace at both images and add again.
    The two successive sums distinguish the contributions even when
    one of the individual gains is zero. -/
theorem particle_trace_choice (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S') (diff : ¬ SameRow Q k l)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (eq : Equivalent F' (SectionAdd Q A' B'))
    (ga : TraceGain Q e o R' S' A' k) (gb : TraceGain Q e o R' S' B' l)
    (hf : TraceGain Q e o R' S' F' h) (fx : F' x u) (live : ¬ SameRow Q u o) :
    SameRow Q h k ∨ SameRow Q h l := by
  have add := (an_group w).reversible.toProbeSum.total
  have read : ∀ x a b u, A' x a → B' x b → F' x u →
      ∃ A B s, am_mul Q e o k a A ∧ am_mul Q e o l b B ∧
        am_mul Q e o h u s ∧ IntrinsicSum Q A B s := by
    intro x a b u ax bx fu
    obtain ⟨y,xy⟩ := ck.total x
    obtain ⟨z,xz⟩ := dk.total x
    obtain ⟨m,fy⟩ := (particle_span w kc two three sf y).1
    obtain ⟨n,fz⟩ := (particle_span w kc two three sf z).1
    obtain ⟨i,j,ay,by',ij⟩ := (eq y m).mp fy
    obtain ⟨p,q,az,bz,pq⟩ := (eq z n).mp fz
    obtain ⟨A,ip⟩ := add i p
    obtain ⟨B,jq⟩ := add j q
    obtain ⟨s,mn⟩ := add m n
    exact ⟨A,B,s,ga x y z a i p A xy xz ax ay az ip,gb x y z b j q B xy xz bx by' bz jq,
      hf x y z u m n s xy xz fu fy fz mn,raq_medial w ij pq ip jq mn⟩
  obtain ⟨a,b,ax,bx,ab⟩ := (eq x u).mp fx
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨z,xz⟩ := dk.total x
  obtain ⟨m,fy⟩ := (particle_span w kc two three sf y).1
  obtain ⟨n,fz⟩ := (particle_span w kc two three sf z).1
  obtain ⟨i,j,ay,by',ij⟩ := (eq y m).mp fy
  obtain ⟨p,q,az,bz,pq⟩ := (eq z n).mp fz
  obtain ⟨A,ip⟩ := add i p
  obtain ⟨B,jq⟩ := add j q
  obtain ⟨s,mn⟩ := add m n
  have ka := ga x y z a i p A xy xz ax ay az ip
  have lb := gb x y z b j q B xy xz bx by' bz jq
  have hu := hf x y z u m n s xy xz fx fy fz mn
  have AB := raq_medial w ij pq ip jq mn
  obtain ⟨I,J,Y,ki,lj,hm,IJ⟩ := read y i j m ay by' fy
  obtain ⟨U,V,Z,kp,lq,hn,UV⟩ := read z p q n az bz fz
  obtain ⟨C,iu⟩ := add I U
  obtain ⟨D,jv⟩ := add J V
  obtain ⟨v,yz⟩ := add Y Z
  have kA := particle_merge w ip ki kp iu
  have lB := particle_merge w jq lj lq jv
  have hs := particle_merge w mn hm hn yz
  have CD := raq_medial w IJ UV iu jv yz
  have rh := ad_axis w hu
  obtain ⟨c,ha,_⟩ := am_total w rh a
  obtain ⟨d,hb,_⟩ := am_total w rh b
  obtain ⟨_,hA,_⟩ := am_total w rh A
  obtain ⟨_,hB,_⟩ := am_total w rh B
  obtain ⟨ca,db⟩ := particle_trace_cancel w diff
    (particle_trace_commute w ka ha hA) (particle_trace_commute w lb hb hB) kA lB
    (ag_distrib w ab ha hb hu) AB (ag_distrib w AB hA hB hs) CD
  rcases ro_cases w a with ao|na
  · have nb : ¬ SameRow Q b o := by
      intro bo
      exact live (am_trans (am_rev ((rc_add_zero w bo).mp ab)) ao)
    have rb := particle_section_aligned w kc sb bx
    exact .inr ((am_cancel w nb (aq_comm w hb rb) (aq_comm w lb rb)).mpr db)
  have ra := particle_section_aligned w kc sa ax
  exact .inl ((am_cancel w na (aq_comm w ha ra) (aq_comm w ka ra)).mpr ca)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceInherit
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Compare the trace equation at the original and reversed inputs.
    Both motions commute with reversal. The even and odd parts receive
    different signs, so cancellation recovers each equation separately. -/
theorem particle_trace_inherit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (diff : ¬ SameRow Q e g)
    (ck : TableAction K R') (dk : TableAction K S')
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (eq : Equivalent F' (SectionAdd Q A' B'))
    (even : SectionGain Q e o A' g e) (odd : SectionGain Q e o B' g g)
    (hf : TraceGain Q e o R' S' F' h) :
    TraceGain Q e o R' S' A' h ∧ TraceGain Q e o R' S' B' h := by
  have add := (an_group w).reversible.toProbeSum.total
  have read : ∀ {x y z a b u v p q m n}, R' x y → S' x z →
      A' x a → A' y u → A' z v → B' x b → B' y p → B' z q →
      IntrinsicSum Q u v m → IntrinsicSum Q p q n →
      ∃ c d, IntrinsicSum Q a b c ∧ IntrinsicSum Q m n d ∧ am_mul Q e o h c d := by
    intro x y z a b u v p q m n xy xz ax ay az bx by' bz uv pq
    obtain ⟨c,ab⟩ := add a b
    obtain ⟨d,mn⟩ := add m n
    obtain ⟨i,up⟩ := add u p
    obtain ⟨j,vq⟩ := add v q
    exact ⟨c,d,ab,mn,hf x y z c i j d xy xz ((eq x c).mpr ⟨a,b,ax,bx,ab⟩)
      ((eq y i).mpr ⟨u,p,ay,by',up⟩) ((eq z j).mpr ⟨v,q,az,bz,vq⟩)
      (raq_medial w uv pq up vq mn)⟩
  have both : ∀ {x y z a b u v p q m n}, R' x y → S' x z →
      A' x a → A' y u → A' z v → B' x b → B' y p → B' z q →
      IntrinsicSum Q u v m → IntrinsicSum Q p q n →
      am_mul Q e o h a m ∧ am_mul Q e o h b n := by
    intro x y z a b u v p q m n xy xz ax ay az bx by' bz uv pq
    obtain ⟨_,_,ab,mn,hc⟩ := read xy xz ax ay az bx by' bz uv pq
    have rg := (an_axis w neg).1
    obtain ⟨x',gx,_⟩ := am_total w rg x
    obtain ⟨y',xy'⟩ := ck.total x'
    obtain ⟨z',xz'⟩ := dk.total x'
    have gy := (hs_action_linear w kc lp ck).2.2.2 xy xy' gx
    have gz := (hs_action_linear w kc lp dk).2.2.2 xz xz' gx
    obtain ⟨_,ea,ax'⟩ := even x x' a gx ax
    obtain ⟨_,eu,ay'⟩ := even y y' u gy ay
    obtain ⟨_,ev,az'⟩ := even z z' v gz az
    obtain ⟨_,gb,bx'⟩ := odd x x' b gx bx
    obtain ⟨_,gp,by''⟩ := odd y y' p gy by'
    obtain ⟨_,gq,bz'⟩ := odd z z' q gz bz
    obtain ⟨_,gn,_⟩ := am_total w rg n
    obtain ⟨_,_,ab',mn',hc'⟩ := read xy' xz' ax' ay' az' bx' by'' bz'
      (ag_distrib w uv eu ev am_one_left) (ag_distrib w pq gp gq gn)
    obtain ⟨_,ha,_⟩ := am_total w (ad_axis w hc) a
    obtain ⟨s,hb,_⟩ := am_total w (ad_axis w hc) b
    obtain ⟨_,gs,_⟩ := am_total w rg s
    have obs := ag_distrib w ab' (raq_cross w ea ha am_one_left) (raq_cross w gb hb gs) hc'
    have rows := particle_trace_cancel w diff am_one_left gs am_one_left gn
      (ag_distrib w ab ha hb hc) mn obs mn'
    exact ⟨am_move w ha am_refl am_refl rows.1,am_move w hb am_refl am_refl rows.2⟩
  have inputs : ∀ x, ∃ a b, A' x a ∧ B' x b := by
    intro x
    obtain ⟨c,fc⟩ := (particle_span w kc two three sf x).1
    obtain ⟨a,b,ax,bx,_⟩ := (eq x c).mp fc
    exact ⟨a,b,ax,bx⟩
  constructor
  · intro x y z a u v m xy xz ax ay az uv
    obtain ⟨_,_,_,bx⟩ := inputs x
    obtain ⟨p,by'⟩ := (particle_span w kc two three sb y).1
    obtain ⟨q,bz⟩ := (particle_span w kc two three sb z).1
    obtain ⟨_,pq⟩ := add p q
    exact (both xy xz ax ay az bx by' bz uv pq).1
  intro x y z b p q n xy xz bx by' bz pq
  obtain ⟨_,_,ax,_⟩ := inputs x
  obtain ⟨u,ay⟩ := (particle_span w kc two three sa y).1
  obtain ⟨v,az⟩ := (particle_span w kc two three sa z).1
  obtain ⟨_,uv⟩ := add u v
  exact (both xy xz ax ay az bx by' bz uv pq).2

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceDistinct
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The two signs of one and two have six unequal pairs of rows. -/
theorem particle_trace_distinct (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o) :
    (¬ SameRow Q r g) ∧ (¬ SameRow Q h e) ∧ (¬ SameRow Q r h) ∧
      (¬ SameRow Q r e) ∧ (¬ SameRow Q g h) ∧ (¬ SameRow Q g e) := by
  have rt : ¬ SameRow Q r g := fun rg => roc_live w (rc_succ (count_one w) two) three
    ((an_group w).single ((ag_rows w rg am_refl am_refl).mp three) (an_swap w neg))
  have re : ¬ SameRow Q r e := fun he => am_one_live w
    ((an_group w).cancel two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2 he)
  exact ⟨rt,fun he => rt (an_unique w (an_swap w ((ag_rows w am_refl he am_refl).mp opp)) neg),
    fun rh => ri_two_live w two ((an_fixed w opp).mp rh),re,
    fun gh => re (an_unique w (an_swap w opp) (an_swap w ((ag_rows w am_refl gh am_refl).mp neg))),
    fun ge => an_distinct w neg (am_rev ge)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceSubtract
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Close the compact span under the recovered difference, retaining
    both the graph equality and the comparison at any representatives. -/
theorem particle_trace_subtract (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A') :
    ∃ B', SectionSpan Q e o (fun _ => True) K B' ∧
      Equivalent F' (SectionAdd Q A' B') ∧
      ∀ x a b u, A' x a → B' x b → F' x u → IntrinsicSum Q a b u := by
  let B' := SectionAdd Q (SectionScale Q e o g A') F'
  have sb : SectionSpan Q e o (fun _ => True) K B' := fun W col mul add eq =>
    add _ _ (mul _ _ (an_axis w neg).1 (sa W col mul add eq)) (sf W col mul add eq)
  have law := an_group w
  have get : ∀ x a u, A' x a → F' x u → ∃ b, B' x b ∧ IntrinsicSum Q a b u := by
    intro x a u ax fx
    obtain ⟨n,an'⟩ := law.reversible.onto a o
    obtain ⟨b,nu⟩ := law.reversible.toProbeSum.total n u
    exact ⟨b,⟨n,u,⟨a,ax,(an_left w neg).mpr an'⟩,fx,nu⟩,
      az_rotate w an' nu (law.reversible.toProbeSum.zero (ra_origin w) u).1⟩
  have read : ∀ x a b u, A' x a → B' x b → F' x u → IntrinsicSum Q a b u := by
    intro x a b u ax bx fx
    obtain ⟨c,cx,ac⟩ := get x a u ax fx
    exact (ag_rows w am_refl (particle_section_single w kc two three sb cx bx) am_refl).mp ac
  refine ⟨B',sb,?_,read⟩
  intro x u
  constructor
  · intro fx
    obtain ⟨a,ax⟩ := (particle_span w kc two three sa x).1
    obtain ⟨b,bx,ab⟩ := get x a u ax fx
    exact ⟨a,b,ax,bx,ab⟩
  intro added
  obtain ⟨a,b,ax,bx,ab⟩ := added
  obtain ⟨v,fv⟩ := (particle_span w kc two three sf x).1
  exact particle_section_rows w kc sf fv (law.single (read x a b v ax bx fv) ab)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceResidual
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Subtract the twice-weighted part of a triple trace.
    The same diagonal contribution occurs on both sides, leaving
    the opposite multiplier on the remaining reading. -/
theorem particle_trace_residual (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ds : IntrinsicSum Q d s o) (twice : IntrinsicSum Q d d k)
    (fa : am_mul Q e o d x u) (sum : IntrinsicSum Q u v y)
    (ty : am_mul Q e o t z y) (da : am_mul Q e o d a z) (ka : am_mul Q e o k a l)
    (ap : IntrinsicSum Q a b x) (aq : IntrinsicSum Q l m v) :
    am_mul Q e o s b m := by
  have law := an_group w
  have zz := ad_right w law twice da da ka
  have ly := ad_right w law three ((ri_double w two).mpr zz) am_one_left ty
  obtain ⟨p,db,_⟩ := am_total w (ad_axis w fa) b
  obtain ⟨q,sb,_⟩ := am_total w (az_diff_axis w (ad_axis w fa) (am_null w) ds) b
  obtain ⟨n,pm⟩ := law.reversible.toProbeSum.total p m
  have yn := raq_medial w (ag_distrib w ap da db fa) aq (an_swap w ly) pm sum
  have no := law.cancel yn (law.reversible.toProbeSum.zero (ra_origin w) y).2 am_refl
  have po := (ag_rows w am_refl am_refl no).mp pm
  exact am_move w sb am_refl am_refl (an_unique w (ad_right w law ds db sb am_zero_left) po)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceLines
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Add two gains only after evaluating both motions on the same
    section at the same input. Right distributivity supplies the sum. -/
theorem particle_trace_gain_add (w : rw_marked Q e o f M D₀ P)
    (fr : MotionGain Q e o R' F' a) (fs : MotionGain Q e o S' F' b)
    (sum : IntrinsicSum Q a b c) : TraceGain Q e o R' S' F' c := by
  intro x y z i j k l xy xz fi fj fk jk
  have aj := fr x y i j xy fi fj
  have bk := fs x z i k xz fi fk
  obtain ⟨m,ci,_⟩ := am_total w (an_sum_axis w (ad_axis w aj) (ad_axis w bk) sum) i
  have group := an_group w
  exact am_move w ci am_refl am_refl (group.single (ad_right w group sum aj bk ci) jk)


/-- On a product, each motion acts on both factors before the two
    images are added. The gains multiply in the same order. -/
theorem particle_trace_gain_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (prod : SectionProduct Q e o F' G' H')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (ab : am_mul Q e o a b c) : MotionGain Q e o R' H' c := by
  intro x y p q xy hp hq
  obtain ⟨i,fi⟩ := (particle_span w kc two three sf x).1
  obtain ⟨j,gj⟩ := (particle_span w kc two three sg x).1
  obtain ⟨k,fk⟩ := (particle_span w kc two three sf y).1
  obtain ⟨l,gl⟩ := (particle_span w kc two three sg y).1
  exact aq_quad w (fr x y i k xy fi fk) (gr x y j l xy gj gl) ab
    (prod x i j p fi gj hp) (prod y k l q fk gl hq)


/-- Match the square in the cube calculation with the negative of
    the opposite phase. The comparison uses agreement of rows. -/
theorem particle_trace_phase (w : rw_marked Q e o f M D₀ P)
    (ph : SixthPair Q e o a b) (neg : IntrinsicSum Q e g o) :
    ∃ m, IntrinsicSum Q b m o ∧ am_mul Q e o a a m ∧ am_mul Q e o a m g := by
  obtain ⟨m,bm⟩ := (an_group w).reversible.onto b o
  obtain ⟨u,aa,au⟩ := sixth_cube w ph neg
  have sq := sixth_square w ph bm
  exact ⟨m,bm,sq,am_move w au am_refl (am_congr w aa sq am_refl am_refl) am_refl⟩


/-- The two reciprocal motions act on all ten witnesses at once.
    The mixed square retains unit gain in each motion. Multiplying
    by that square brings each primitive gain back in degree three. -/
theorem particle_trace_lines (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (all : ∀ y, H' y e)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (sc : SectionSpan Q e o (fun _ => True) K C')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (gg : SectionProduct Q e o G' G' C') (fa : SectionProduct Q e o F' A' D')
    (fb : SectionProduct Q e o F' B' U') (gc : SectionProduct Q e o G' C' W')
    (gb : SectionProduct Q e o G' B' V') :
    TraceGain Q e o R' S' H' r ∧ TraceGain Q e o R' S' F' e ∧ TraceGain Q e o R' S' G' e ∧
    TraceGain Q e o R' S' A' g ∧ TraceGain Q e o R' S' B' r ∧ TraceGain Q e o R' S' C' g ∧
    TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧ TraceGain Q e o R' S' V' e ∧
    TraceGain Q e o R' S' W' h ∧
    MotionGain Q e o R' D' g ∧ MotionGain Q e o S' D' g ∧
    MotionGain Q e o R' W' g ∧ MotionGain Q e o S' W' g := by
  have same : ∀ x z, H' x z → SameRow Q e z :=
    fun x _ hz => particle_section_single w kc two three sh (all x) hz
  have fixed : ∀ T', MotionGain Q e o T' H' e := fun _ x y i j _ hi hj =>
    am_move w am_one_left am_refl (same x i hi) (same y j hj)
  have rev := sixth_reverse w ph
  obtain ⟨m,bm,aa,am⟩ := particle_trace_phase w ph neg
  obtain ⟨n,an,bb,bn⟩ := particle_trace_phase w rev neg
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,mn⟩ := total m n
  obtain ⟨_,add⟩ := total g g
  have mg := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w bm an rev.2.1 mn) neg)).mp mn
  have gh := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w neg neg two add) opp)).mp add
  have ar := particle_trace_gain_product w kc two three sf sf ff fr fr aa
  have az := particle_trace_gain_product w kc two three sf sf ff fs fs bb
  have br := particle_trace_gain_product w kc two three sf sg fg fr gr ph.2.2
  have bz := particle_trace_gain_product w kc two three sf sg fg fs gs rev.2.2
  have cr := particle_trace_gain_product w kc two three sg sg gg gr gr bb
  have cz := particle_trace_gain_product w kc two three sg sg gg gs gs aa
  have ae := am_one_right w rev.1
  have be := am_one_right w ph.1
  exact ⟨particle_trace_gain_add w (fixed R') (fixed S') two,
    particle_trace_gain_add w fr fs ph.2.1,particle_trace_gain_add w gr gs rev.2.1,
    particle_trace_gain_add w ar az mg,particle_trace_gain_add w br bz two,
    particle_trace_gain_add w cr cz (an_swap w mg),
    particle_trace_gain_add w (particle_trace_gain_product w kc two three sf sa fa fr ar am)
      (particle_trace_gain_product w kc two three sf sa fa fs az bn) gh,
    particle_trace_gain_add w (particle_trace_gain_product w kc two three sf sb fb fr br ae)
      (particle_trace_gain_product w kc two three sf sb fb fs bz be) ph.2.1,
    particle_trace_gain_add w (particle_trace_gain_product w kc two three sg sb gb gr br be)
      (particle_trace_gain_product w kc two three sg sb gb gs bz ae) rev.2.1,
    particle_trace_gain_add w (particle_trace_gain_product w kc two three sg sc gc gr cr bn)
      (particle_trace_gain_product w kc two three sg sc gc gs cz am) gh,
    particle_trace_gain_product w kc two three sf sa fa fr ar am,
    particle_trace_gain_product w kc two three sf sa fa fs az bn,
    particle_trace_gain_product w kc two three sg sc gc gr cr bn,
    particle_trace_gain_product w kc two three sg sc gc gs cz am⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceSplit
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A signed section is an exact sum of a common motion response and
    a remainder. The response of the remainder follows by cancellation. -/
theorem particle_trace_split (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (neg : IntrinsicSum Q e g o) (sq : am_mul Q e o d d e)
    (ds : IntrinsicSum Q d s o) (twice : IntrinsicSum Q d d k)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (par : SectionGain Q e o F' g d) :
    ∃ A' B', SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
      Equivalent F' (SectionAdd Q A' B') ∧
      TraceGain Q e o R' S' A' k ∧ TraceGain Q e o R' S' B' s := by
  obtain ⟨A',sa,avg⟩ := particle_trace_average w kc two three ck dk sq sf
  obtain ⟨ar,az⟩ := particle_trace_move w kc two three ck dk back inv neg sq sf par avg
  have ga := particle_trace_gain_add w ar az twice
  obtain ⟨B',sb,eq,read⟩ := particle_trace_subtract w kc two three neg sf sa
  refine ⟨A',B',sa,sb,eq,ga,?_⟩
  intro x y z b i j m xy xz bx bi bj ij
  obtain ⟨X₁,fx⟩ := (particle_span w kc two three sf x).1
  obtain ⟨Y,fy⟩ := (particle_span w kc two three sf y).1
  obtain ⟨Z,fz⟩ := (particle_span w kc two three sf z).1
  obtain ⟨a,ax⟩ := (particle_span w kc two three sa x).1
  obtain ⟨p,ay⟩ := (particle_span w kc two three sa y).1
  obtain ⟨q,aq⟩ := (particle_span w kc two three sa z).1
  obtain ⟨l,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  obtain ⟨_,_,_,_,fa,yz,uv,da,tj⟩ := avg x y z X₁ Y Z a xy xz fx fy fz ax
  have lm := raq_medial w (read y p i Y ay bi fy) (read z q j Z aq bj fz) pq ij yz
  exact particle_trace_residual w two three ds twice fa uv tj da
    (ga x y z a p q l xy xz ax ay aq pq) (read x a b X₁ ax bx fx) lm

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceParity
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Under reversal of the input the constant and quadratic parts
    are fixed together. The linear and cubic parts reverse together. -/
theorem particle_trace_parity (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (sf : SectionSpan Q e o (fun _ => True) K F') :
    ∃ A' B', SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
      Equivalent F' (SectionAdd Q A' B') ∧ SectionGain Q e o A' g e ∧ SectionGain Q e o B' g g := by
  have combine : ∀ {U' V' : X → X → Prop} {h : X},
      SectionGain Q e o U' g h → SectionGain Q e o V' g h →
      SectionGain Q e o (SectionAdd Q U' V') g h := by
    rintro U' V' h gu gv x y z gx ⟨a,b,ua,vb,ab⟩
    obtain ⟨c,ha,uc⟩ := gu x y a gx ua
    obtain ⟨d,hb,vd⟩ := gv x y b gx vb
    obtain ⟨p,hz,_⟩ := am_total w (ad_axis w ha) z
    exact ⟨p,hz,c,d,uc,vd,ag_distrib w ab ha hb hz⟩
  obtain ⟨A',B',C',D',sa,sb,sc,sd,pa,pb,pc,pd,_,sum,_⟩ :=
    (particle_direct_sum w kc two three).1 F' sf
  have gg := sign_unit w neg
  have rg := ad_axis w gg
  have one := rpow_one w rg
  have sq := rpow_succ one two gg
  have cube := rpow_succ sq three (am_one_right w rg)
  exact ⟨SectionAdd Q A' C',SectionAdd Q B' D',
    fun _ col mul add eq => add _ _ (sa _ col mul add eq) (sc _ col mul add eq),
    fun _ col mul add eq => add _ _ (sb _ col mul add eq) (sd _ col mul add eq),sum,
    combine (particle_power_gain w pa (rpow_zero rg)) (particle_power_gain w pc sq),
    combine (particle_power_gain w pb one) (particle_power_gain w pd cube)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceRestrict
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

theorem particle_trace_twice (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (two : IntrinsicSum Q e e r) (opp : IntrinsicSum Q r h o) :
    IntrinsicSum Q g g h := by
  obtain ⟨u,gg⟩ := (an_group w).reversible.toProbeSum.total g g
  exact (ag_rows w am_refl am_refl (an_unique w (raq_neg_add w neg neg two gg) opp)).mp gg


/-- The even and odd parts of a common response inherit it. On any
    live value of either part the response has one of two possible rows. -/
theorem particle_trace_restrict (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (eq : Equivalent F' (SectionAdd Q A' B'))
    (even : SectionGain Q e o A' g e) (odd : SectionGain Q e o B' g g)
    (hf : TraceGain Q e o R' S' F' p) :
    (∀ x a, A' x a → (¬ SameRow Q a o) → SameRow Q p r ∨ SameRow Q p g) ∧
    (∀ x b, B' x b → (¬ SameRow Q b o) → SameRow Q p h ∨ SameRow Q p e) := by
  obtain ⟨rg,he,_⟩ := particle_trace_distinct w two three neg opp
  obtain ⟨ha,hb⟩ := particle_trace_inherit w kc lp two three neg (an_distinct w neg)
    ck dk sf sa sb eq even odd hf
  constructor
  · obtain ⟨_,_,sc,sd,eq',gc,gd⟩ := particle_trace_split w kc two three ck dk back inv
      neg am_one_left neg two sa even
    intro x a ax live
    exact particle_trace_choice w kc two three ck dk rg sa sc sd eq' gc gd ha ax live
  obtain ⟨_,_,sc,sd,eq',gc,gd⟩ := particle_trace_split w kc two three ck dk back inv
    neg (sign_unit w neg) (an_swap w neg) (particle_trace_twice w neg two opp) sb odd
  intro x b bx live
  exact particle_trace_choice w kc two three ck dk he sb sc sd eq' gc gd hb bx live


/-- Every live compact reading with a single trace response belongs to
    the resulting list, even when no power, product or frame is given. -/
theorem particle_trace_only (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (hf : TraceGain Q e o R' S' F' p) (fx : F' x u) (live : ¬ SameRow Q u o) :
    (SameRow Q p r ∨ SameRow Q p g) ∨ (SameRow Q p h ∨ SameRow Q p e) := by
  obtain ⟨A',B',sa,sb,eq,even,odd⟩ := particle_trace_parity w kc two three neg sf
  obtain ⟨left,right⟩ := particle_trace_restrict w kc lp two three neg opp ck dk back inv
    sf sa sb eq even odd hf
  obtain ⟨a,b,ax,bx,ab⟩ := (eq x u).mp fx
  rcases ro_cases w a with ao|na
  · exact .inr (right x b bx (fun bo => live (am_trans (am_rev ((rc_add_zero w bo).mp ab)) ao)))
  exact .inl (left x a ax na)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceSign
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A trace response determines parity, including for the identically
    zero section. Neither parity is imposed on a proposed decomposition. -/
theorem particle_trace_sign (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (hf : TraceGain Q e o R' S' F' p) :
    ((SameRow Q p r ∨ SameRow Q p g) → SectionGain Q e o F' g e) ∧
    ((SameRow Q p h ∨ SameRow Q p e) → SectionGain Q e o F' g g) := by
  obtain ⟨A',B',sa,sb,eq,even,odd⟩ := particle_trace_parity w kc two three neg sf
  obtain ⟨left,right⟩ := particle_trace_restrict w kc lp two three neg opp ck dk back inv
    sf sa sb eq even odd hf
  obtain ⟨_,_,rh,re,gh,ge⟩ := particle_trace_distinct w two three neg opp
  have disjoint : (SameRow Q p r ∨ SameRow Q p g) → (SameRow Q p h ∨ SameRow Q p e) → False := by
    intro l m
    rcases l with pr|pg
    · exact m.elim (fun ph => rh (am_trans (am_rev pr) ph)) (fun pe => re (am_trans (am_rev pr) pe))
    exact m.elim (fun ph => gh (am_trans (am_rev pg) ph)) (fun pe => ge (am_trans (am_rev pg) pe))
  constructor
  · intro l x y z gx fx
    have zero : ∀ x b, B' x b → SameRow Q b o := by
      intro x b bx
      exact (ro_cases w b).elim (fun bo => bo) (fun live => False.elim (disjoint l (right x b bx live)))
    obtain ⟨a,b,ax,bx,ab⟩ := (eq x z).mp fx
    have az := particle_section_rows w kc sa ax ((rc_add_zero w (zero x b bx)).mp ab)
    obtain ⟨c,ez,cy⟩ := even x y z gx az
    obtain ⟨v,vy⟩ := (particle_span w kc two three sb y).1
    exact ⟨c,ez,(eq y c).mpr ⟨c,v,cy,vy,(rc_add_zero w (zero y v vy)).mpr am_refl⟩⟩
  intro m x y z gx fx
  have zero : ∀ x a, A' x a → SameRow Q a o := by
    intro x a ax
    exact (ro_cases w a).elim (fun ao => ao) (fun live => False.elim (disjoint (left x a ax live) m))
  obtain ⟨a,b,ax,bx,ab⟩ := (eq x z).mp fx
  have bz := particle_section_rows w kc sb bx ((rc_add_zero w (zero x a ax)).mp (an_swap w ab))
  obtain ⟨c,gz,cy⟩ := odd x y z gx bz
  obtain ⟨v,vy⟩ := (particle_span w kc two three sa y).1
  exact ⟨c,gz,(eq y c).mpr ⟨v,c,vy,cy,an_swap w ((rc_add_zero w (zero y v vy)).mpr am_refl)⟩⟩


theorem particle_trace_joint (w : rw_marked Q e o f M D₀ P)
    (ga : SectionGain Q e o A' g d) (gb : SectionGain Q e o B' g d) :
    SectionGain Q e o (SectionAdd Q A' B') g d := by
  intro x y z gx sum
  obtain ⟨a,b,ax,bx,ab⟩ := sum
  obtain ⟨c,da,cy⟩ := ga x y a gx ax
  obtain ⟨i,db,iy⟩ := gb x y b gx bx
  obtain ⟨v,dz,_⟩ := am_total w (ad_axis w da) z
  exact ⟨v,dz,c,i,cy,iy,ag_distrib w ab da db dz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceUnique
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- To identify the two summands at every input it suffices to find
    a second common reading with distinct gains. Equality of rows at
    each input gives agreement of the entire section graphs. -/
theorem particle_trace_compare (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (diff : ¬ SameRow Q k l)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (sc : SectionSpan Q e o (fun _ => True) K C')
    (sd : SectionSpan Q e o (fun _ => True) K D')
    (eq1 : Equivalent F' (SectionAdd Q A' B')) (eq2 : Equivalent F' (SectionAdd Q C' D'))
    (read : ∀ x a b c d, A' x a → B' x b → C' x c → D' x d →
      ∃ A B C D p, am_mul Q e o k a A ∧ am_mul Q e o l b B ∧
        am_mul Q e o k c C ∧ am_mul Q e o l d D ∧ IntrinsicSum Q A B p ∧ IntrinsicSum Q C D p) :
    Equivalent A' C' ∧ Equivalent B' D' := by
  have both : ∀ x, ∃ a b, A' x a ∧ B' x b ∧ C' x a ∧ D' x b := by
    intro x
    obtain ⟨u,fu⟩ := (particle_span w kc two three sf x).1
    obtain ⟨a,b,ax,bx,ab⟩ := (eq1 x u).mp fu
    obtain ⟨c,d,cx,dx,cd⟩ := (eq2 x u).mp fu
    obtain ⟨_,_,_,_,_,ka,lb,kc',ld,left,right⟩ := read x a b c d ax bx cx dx
    obtain ⟨ac,bd⟩ := particle_trace_cancel w diff ka lb kc' ld ab cd left right
    exact ⟨a,b,ax,bx,particle_section_rows w kc sc cx (am_rev ac),
      particle_section_rows w kc sd dx (am_rev bd)⟩
  constructor
  · intro x z
    obtain ⟨_,_,ax,_,cx,_⟩ := both x
    exact ⟨fun az => particle_section_rows w kc sc cx (particle_section_single w kc two three sa ax az),
      fun cz => particle_section_rows w kc sa ax (particle_section_single w kc two three sc cx cz)⟩
  intro x z
  obtain ⟨_,_,_,bx,_,dx⟩ := both x
  exact ⟨fun bz => particle_section_rows w kc sd dx (particle_section_single w kc two three sb bx bz),
    fun dz => particle_section_rows w kc sb bx (particle_section_single w kc two three sd dx dz)⟩


/-- Compare the two decompositions at the very same pair of moved
    points. Regrouping the readings there yields the trace of each
    summand, and the sum of these traces is common to both proposals. -/
theorem particle_trace_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S') (diff : ¬ SameRow Q k l)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (sc : SectionSpan Q e o (fun _ => True) K C')
    (sd : SectionSpan Q e o (fun _ => True) K D')
    (eq1 : Equivalent F' (SectionAdd Q A' B')) (eq2 : Equivalent F' (SectionAdd Q C' D'))
    (ga : TraceGain Q e o R' S' A' k) (gb : TraceGain Q e o R' S' B' l)
    (gc : TraceGain Q e o R' S' C' k) (gd : TraceGain Q e o R' S' D' l) :
    Equivalent A' C' ∧ Equivalent B' D' := by
  refine particle_trace_compare w kc two three diff sf sa sb sc sd eq1 eq2 ?_
  intro x a b c d ax bx cx dx
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨z,xz⟩ := dk.total x
  obtain ⟨u,fy⟩ := (particle_span w kc two three sf y).1
  obtain ⟨v,fz⟩ := (particle_span w kc two three sf z).1
  obtain ⟨i,j,ay,by',ij⟩ := (eq1 y u).mp fy
  obtain ⟨m,n,az,bz,mn⟩ := (eq1 z v).mp fz
  obtain ⟨I,J,cy,dy,IJ⟩ := (eq2 y u).mp fy
  obtain ⟨U,V,cz,dz,UV⟩ := (eq2 z v).mp fz
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,uv⟩ := add u v
  obtain ⟨A,im⟩ := add i m
  obtain ⟨B,jn⟩ := add j n
  obtain ⟨C,iu⟩ := add I U
  obtain ⟨D,jv⟩ := add J V
  exact ⟨A,B,C,D,p,ga x y z a i m A xy xz ax ay az im,gb x y z b j n B xy xz bx by' bz jn,
    gc x y z c I U C xy xz cx cy cz iu,gd x y z d J V D xy xz dx dy dz jv,
    raq_medial w ij mn im jn uv,raq_medial w IJ UV iu jv uv⟩


/-- Reversal supplies the second reading for the even and odd parts.
    The same reversed point works for both proposed decompositions. -/
theorem particle_trace_parity_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (diff : ¬ SameRow Q e g)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (sc : SectionSpan Q e o (fun _ => True) K C')
    (sd : SectionSpan Q e o (fun _ => True) K D')
    (eq1 : Equivalent F' (SectionAdd Q A' B')) (eq2 : Equivalent F' (SectionAdd Q C' D'))
    (ga : SectionGain Q e o A' g e) (gb : SectionGain Q e o B' g g)
    (gc : SectionGain Q e o C' g e) (gd : SectionGain Q e o D' g g) :
    Equivalent A' C' ∧ Equivalent B' D' := by
  refine particle_trace_compare w kc two three diff sf sa sb sc sd eq1 eq2 ?_
  intro x a b c d ax bx cx dx
  obtain ⟨y,xy,_⟩ := am_total w (an_axis w neg).1 x
  obtain ⟨A,ea,ay⟩ := ga x y a xy ax
  obtain ⟨B,gb',by'⟩ := gb x y b xy bx
  obtain ⟨C,ec,cy⟩ := gc x y c xy cx
  obtain ⟨D,gd',dy⟩ := gd x y d xy dx
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,ab⟩ := add A B
  obtain ⟨q,cd⟩ := add C D
  have fp := (eq1 y p).mpr ⟨A,B,ay,by',ab⟩
  have fq := (eq2 y q).mpr ⟨C,D,cy,dy,cd⟩
  have qp := particle_section_single w kc two three sf fq fp
  exact ⟨A,B,C,D,p,ea,gb',ec,gd',ab,(ag_rows w am_refl am_refl qp).mp cd⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceParts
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Record the four equations after deriving the split. The test uses
    no parity, order, axis, particular product or motion orientation. -/
def TraceParts (Q : X → X → Prop) (e o r g h : X) (K : X → X → X → Prop)
    (R' S' F' A' B' C' D' : X → X → Prop) : Prop :=
  SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
  SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
  Equivalent F' (SectionAdd Q (SectionAdd Q A' B') (SectionAdd Q C' D')) ∧
  TraceGain Q e o R' S' A' r ∧ TraceGain Q e o R' S' B' g ∧
  TraceGain Q e o R' S' C' h ∧ TraceGain Q e o R' S' D' e


theorem particle_trace_parts (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (sf : SectionSpan Q e o (fun _ => True) K F') :
    ∃ A' B' C' D', TraceParts Q e o r g h K R' S' F' A' B' C' D' := by
  obtain ⟨G',H',sg,sh,eq,even,odd⟩ := particle_trace_parity w kc two three neg sf
  obtain ⟨A',B',sa,sb,ab,ga,gb⟩ := particle_trace_split w kc two three ck dk back inv
    neg am_one_left neg two sg even
  obtain ⟨C',D',sc,sd,cd,gc,gd⟩ := particle_trace_split w kc two three ck dk back inv
    neg (sign_unit w neg) (an_swap w neg) (particle_trace_twice w neg two opp) sh odd
  refine ⟨A',B',C',D',sa,sb,sc,sd,?_,ga,gb,gc,gd⟩
  intro x z
  constructor
  · intro fx
    obtain ⟨a,b,ax,bx,sum⟩ := (eq x z).mp fx
    exact ⟨a,b,(ab x a).mp ax,(cd x b).mp bx,sum⟩
  intro added
  obtain ⟨a,b,ax,bx,sum⟩ := added
  exact (eq x z).mpr ⟨a,b,(ab x a).mpr ax,(cd x b).mpr bx,sum⟩


theorem particle_trace_span (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B') :
    SectionSpan Q e o (fun _ => True) K (SectionAdd Q A' B') :=
  fun W col mul add eq => add _ _ (sa W col mul add eq) (sb W col mul add eq)


theorem particle_trace_parts_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (left : TraceParts Q e o r g h K R' S' F' A' B' C' D')
    (right : TraceParts Q e o r g h K R' S' F' U' V' W' Z') :
    Equivalent A' U' ∧ Equivalent B' V' ∧ Equivalent C' W' ∧ Equivalent D' Z' := by
  obtain ⟨sa,sb,sc,sd,sum,ga,gb,gc,gd⟩ := left
  obtain ⟨su,sv,sw,sz,total,gu,gv,gw,gz⟩ := right
  have ab := particle_trace_span sa sb
  have cd := particle_trace_span sc sd
  have uv := particle_trace_span su sv
  have wz := particle_trace_span sw sz
  obtain ⟨even,odd⟩ := particle_trace_parity_unique w kc two three neg (an_distinct w neg)
    sf ab cd uv wz sum total
    (particle_trace_joint w
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv sa ga).1 (.inl am_refl))
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv sb gb).1 (.inr am_refl)))
    (particle_trace_joint w
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv sc gc).2 (.inl am_refl))
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv sd gd).2 (.inr am_refl)))
    (particle_trace_joint w
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv su gu).1 (.inl am_refl))
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv sv gv).1 (.inr am_refl)))
    (particle_trace_joint w
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv sw gw).2 (.inl am_refl))
      ((particle_trace_sign w kc lp two three neg opp ck dk back inv sz gz).2 (.inr am_refl)))
  obtain ⟨rg,he,_⟩ := particle_trace_distinct w two three neg opp
  obtain ⟨au,bv⟩ := particle_trace_unique w kc two three ck dk rg ab sa sb su sv
    (fun _ _ => Iff.rfl) even ga gb gu gv
  exact ⟨au,bv,particle_trace_unique w kc two three ck dk he cd sc sd sw sz
    (fun _ _ => Iff.rfl) odd gc gd gw gz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceExact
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Neither the test nor the resulting split distinguishes an ordering
    of the two motions. -/
theorem particle_trace_reverse (w : rw_marked Q e o f M D₀ P) :
    TraceGain Q e o R' S' F' p ↔ TraceGain Q e o S' R' F' p :=
  ⟨fun h x y z a b c d xy xz fa fb fc bc => h x z y a c b d xz xy fa fc fb (an_swap w bc),
    fun h x y z a b c d xy xz fa fb fc bc => h x z y a c b d xz xy fa fc fb (an_swap w bc)⟩


theorem particle_trace_exact (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (all : ∀ p, (SameRow Q p r ∨ SameRow Q p g) ∨ (SameRow Q p h ∨ SameRow Q p e) →
      ∃ J', SectionSpan Q e o (fun _ => True) K J' ∧ J' x e ∧ TraceGain Q e o R' S' J' p) :
    ∀ p, (∃ J', SectionSpan Q e o (fun _ => True) K J' ∧
        (∃ x z, J' x z ∧ ¬ SameRow Q z o) ∧ TraceGain Q e o R' S' J' p) ↔
        (SameRow Q p r ∨ SameRow Q p g) ∨ (SameRow Q p h ∨ SameRow Q p e) := by
  intro p
  constructor
  · rintro ⟨J',sj,⟨y,z,jy,live⟩,gain⟩
    exact particle_trace_only w kc lp two three neg opp ck dk back inv sj gain jy live
  intro allowed
  obtain ⟨J',sj,jx,gain⟩ := all p allowed
  exact ⟨J',sj,⟨x,e,jx,am_one_live w⟩,gain⟩


theorem particle_trace_row (w : rw_marked Q e o f M D₀ P)
    (gain : TraceGain Q e o R' S' F' p) (ap : SameRow Q a p) :
    TraceGain Q e o R' S' F' a :=
  fun x y z i j k l xy xz fi fj fk jk =>
    am_move w (gain x y z i j k l xy xz fi fj fk jk) (am_rev ap) am_refl am_refl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceAll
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The decomposition works for every pair of compact motions whose
    images add to the input. It requires no choice of product. -/
theorem particle_trace_all (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o) :
    ∀ R' S', TableAction K R' → TableAction K S' →
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) →
      (∀ x y, R' x y ↔ S' y x) ∧
      (∀ F' p, TraceGain Q e o R' S' F' p ↔ TraceGain Q e o S' R' F' p) ∧
      ∀ F', SectionSpan Q e o (fun _ => True) K F' →
        (∀ p, TraceGain Q e o R' S' F' p → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
          (SameRow Q p r ∨ SameRow Q p g) ∨ (SameRow Q p h ∨ SameRow Q p e)) ∧
        ∃ A' B' C' D', TraceParts Q e o r g h K R' S' F' A' B' C' D' ∧
          ∀ U' V' W' Z', TraceParts Q e o r g h K R' S' F' U' V' W' Z' →
            Equivalent A' U' ∧ Equivalent B' V' ∧ Equivalent C' W' ∧ Equivalent D' Z' := by
  intro R' S' ck dk back
  have inv := particle_factor_inverse w kc lp ck dk back
  refine ⟨inv,fun _ _ => particle_trace_reverse w,?_⟩
  intro F' sf
  obtain ⟨A',B',C',D',parts⟩ := particle_trace_parts w kc two three neg opp ck dk back inv sf
  refine ⟨?_,A',B',C',D',parts,?_⟩
  · rintro p gain ⟨x,z,fx,live⟩
    exact particle_trace_only w kc lp two three neg opp ck dk back inv sf gain fx live
  intro U' V' W' Z' other
  exact particle_trace_parts_unique w kc lp two three neg opp ck dk back inv sf parts other

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceOblique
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A common multiplier on a sum must give the sum of the two
    multiplied readings at every input. Use both motions at the same
    input and group their four readings in the two orders. -/
theorem particle_trace_mixed (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (ck : TableAction K R') (dk : TableAction K S')
    (ga : TraceGain Q e o R' S' A' g) (gb : TraceGain Q e o R' S' B' l)
    (gain : TraceGain Q e o R' S' (SectionAdd Q A' B') h)
    {x a b c i j k : X} (ax : A' x a) (bx : B' x b) (ab : IntrinsicSum Q a b c)
    (ai : am_mul Q e o g a i) (bj : am_mul Q e o l b j) (ij : IntrinsicSum Q i j k) :
    am_mul Q e o h c k := by
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨z,xz⟩ := dk.total x
  obtain ⟨u,ay⟩ := (particle_span w kc two three sa y).1
  obtain ⟨v,az⟩ := (particle_span w kc two three sa z).1
  obtain ⟨p,by'⟩ := (particle_span w kc two three sb y).1
  obtain ⟨q,bz⟩ := (particle_span w kc two three sb z).1
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,uv⟩ := add u v
  obtain ⟨n,pq⟩ := add p q
  obtain ⟨d,up⟩ := add u p
  obtain ⟨s,vq⟩ := add v q
  have mi := am_congr w (ga x y z a u v m xy xz ax ay az uv) ai am_refl am_refl
  have nj := am_congr w (gb x y z b p q n xy xz bx by' bz pq) bj am_refl am_refl
  exact gain x y z c d s k xy xz ⟨a,b,ax,bx,ab⟩ ⟨u,p,ay,by',up⟩ ⟨v,q,az,bz,vq⟩
    (raq_medial w uv pq up vq ((ag_rows w mi nj am_refl).mpr ij))


/-- The oblique quadratic is live and has order two. Its zeros fail
    both tests for a resolved line. At the first unit its trace reads
    the square alone. At the sum of the frame points both components
    read one, so a common multiplier would identify minus one and two. -/
theorem particle_trace_oblique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (neg : IntrinsicSum Q e g o)
    (pair : PairResolution Q e o F' G')
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (ck : TableAction K R') (dk : TableAction K S')
    (ga : TraceGain Q e o R' S' A' g) (gb : TraceGain Q e o R' S' B' r) :
    let H' := SectionAdd Q A' B'
    PowerSpace Q e o K r H' ∧ H' e e ∧ (¬ ResolvedLine Q e o K L H') ∧
      ¬ ∃ h, TraceGain Q e o R' S' H' h := by
  let H' := SectionAdd Q A' B'
  have ph : PowerSpace Q e o K r H' := (particle_power_space w kc lp r).2.1.2 A' B' pa pb
  obtain ⟨_,v,basis,_,second⟩ := (particle_resolution_labels w kc lp).mp pair
  have ee := (particle_primitive_basis w).2.1
  have vv := basis.2.2.1
  have ev := (particle_product_pair w kc lp ee vv first second).mp pair
  have frame : PlaneFrame Q e o e e v := ⟨am_one_live w,ee,vv,ev⟩
  have pf := (particle_primitive_label w kc two three (F':=F')).mpr ⟨e,first⟩
  have pg := (particle_primitive_label w kc two three (F':=G')).mpr ⟨v,second⟩
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have fe := (first e e).mpr ee
  have ge := (second e o).mpr ev
  have ae := particle_line_unit_product w kc two three pa.1 ff fe fe
  have be := (particle_orbit_product_zero w kc two three pf.1 pg.1 pb.1 fg e).mpr (.inr ge)
  have he : H' e e := ⟨e,o,ae,be,(zero e).2⟩
  refine ⟨ph,he,?_,?_⟩
  · intro resolved
    obtain ⟨k,four⟩ := add t e
    let U' := SectionAdd Q F' G'
    have pu : PowerSpace Q e o K e U' := (particle_power_space w kc lp e).2.1.2 F' G' pf pg
    have factor : SectionProduct Q e o F' U' H' := by
      rintro x a b c fa ⟨i,j,fi,gj,ij⟩ ⟨p,q,ap,bq,pq⟩
      exact particle_merge w ij (ff x a i p fa fi ap) (fg x a j q fa gj bq) pq
    have blank := particle_orbit_product_zero w kc two three pf.1 pu.1 ph.1 factor
    rcases particle_product_split w kc lp two three four ph resolved with closed|orth
    · obtain ⟨d,gd,_⟩ := am_total w (an_axis w neg).1 v
      obtain ⟨z,ed⟩ := add e d
      have exp : FrameSum Q e o e v e g z := ⟨e,d,am_one_left,gd,ed⟩
      obtain ⟨ze,zv⟩ := particle_frame_coeff w frame exp
      have uz : U' z o := ⟨e,g,(first z e).mpr ze,(second z g).mpr zv,neg⟩
      have fv := (first v o).mpr (ap_swap w ev am_star_zero)
      have sum := particle_regroup w ed (an_swap w ((an_left w neg).mp gd)) (zero e).2
      have ho := closed z v e ((blank z).mpr (.inr uz)) ((blank v).mpr (.inl fv)) sum
      exact am_one_live w (particle_section_single w kc two three ph.1 he ho)
    obtain ⟨y,label⟩ := (particle_primitive_label w kc two three).mp pu
    have read : ∀ x, H' x o → ap_value Q e o x e o ∨ ap_value Q e o x y o := by
      intro x hx
      rcases (blank x).mp hx with fx|ux
      · exact .inl ((first x o).mp fx)
      exact .inr ((label x o).mp ux)
    obtain ⟨i,j,ij,hi,hj⟩ := orth
    exact particle_oblique_frame w ((label e e).mp ⟨e,o,fe,ge,(zero e).2⟩)
      ij (read i hi) (read j hj)
  rintro ⟨h,gain⟩
  have cr := rc_succ (count_one w) two
  have ar := am_star_axis w (rc_self w cr)
  have eg := am_one_right w (an_axis w neg).1
  have hg := particle_trace_mixed w kc two three pa.1 pb.1 ck dk ga gb gain
    ae be (zero e).2 eg (am_zero_right w ar) (zero g).2
  obtain ⟨x,ex⟩ := add e v
  have exp : FrameSum Q e o e v e e x := ⟨e,v,am_one_left,am_one_left,ex⟩
  obtain ⟨xe,xv⟩ := particle_frame_coeff w frame exp
  have fx := (first x e).mpr xe
  have ax := particle_line_unit_product w kc two three pa.1 ff fx fx
  have bx := particle_line_unit_product w kc two three pb.1 fg fx ((second x e).mpr xv)
  obtain ⟨s,gr⟩ := add g r
  have hs := particle_trace_mixed w kc two three pa.1 pb.1 ck dk ga gb gain
    ax bx two eg (am_one_right w ar) gr
  have same := law.cancel (ag_distrib w two hg hg hs) gr am_refl
  exact roc_live w cr three (law.single three ((ag_rows w same am_refl am_refl).mp (an_swap w neg)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceExtract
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Read the mixed product from the three evaluations of the whole
    quadratic. Returning its graph also handles a zero product value. -/
theorem particle_trace_extract (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (ga : TraceGain Q e o R' S' A' g) (gb : TraceGain Q e o R' S' B' r) :
    let H' := SectionAdd Q A' B'
    ∀ x y z i j k d v, R' x y → S' x z → H' x i → H' y j → H' z k →
      IntrinsicSum Q j k d → IntrinsicSum Q i d v → ∀ b, B' x b ↔ am_mul Q e o t b v := by
  intro H' x y z i j k d v xy xz ix jy kz jk id' b
  obtain ⟨a,c,ax,cx,ac⟩ := ix
  obtain ⟨p,q,py,qy,pq⟩ := jy
  obtain ⟨m,n,mz,nz,mn⟩ := kz
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,pm⟩ := add p m
  obtain ⟨l,qn⟩ := add q n
  have au := (an_left w neg).mp (ga x y z a p m u xy xz ax py mz pm)
  have rc := gb x y z c q n l xy xz cx qy nz qn
  have ul := raq_medial w pq mn pm qn jk
  have cr := rc_succ (count_one w) two
  obtain ⟨w',tc,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ cr three))) c
  have cw := ad_right w (an_group w) (an_swap w three) am_one_left rc tc
  have wv := raq_medial w ac ul au cw id'
  have tv := am_move w tc am_refl am_refl
    ((an_group w).single ((an_group w).reversible.toProbeSum.zero (ra_origin w) w').1 wv)
  exact ⟨fun bx => am_move w tv am_refl (particle_section_single w kc two three sb cx bx) am_refl,
    fun tb => particle_section_rows w kc sb cx ((am_cancel w (roc_live w cr three) tv tb).mpr am_refl)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceCubes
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The two outer cubics disagree at both frame directions, so even
    after allowing a rescaling they cannot describe the same reading. -/
theorem particle_trace_cubes (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sc : SectionSpan Q e o (fun _ => True) K C')
    (sd : SectionSpan Q e o (fun _ => True) K D')
    (sw : SectionSpan Q e o (fun _ => True) K W')
    (ff : SectionProduct Q e o F' F' A') (gg : SectionProduct Q e o G' G' C')
    (fa : SectionProduct Q e o F' A' D') (gc : SectionProduct Q e o G' C' W') :
    D' e e ∧ W' e o ∧ (∃ v, D' v o ∧ W' v e) ∧
    (¬ ∃ p, SectionRatio Q e o D' W' p) ∧ (¬ ∃ p, SectionRatio Q e o W' D' p) := by
  obtain ⟨_,v,basis,_,second⟩ := (particle_resolution_labels w kc lp).mp pair
  have ee := (particle_primitive_basis w).2.1
  have vv := basis.2.2.1
  have ev := (particle_product_pair w kc lp ee vv first second).mp pair
  have pf := (particle_primitive_label w kc two three (F':=F')).mpr ⟨e,first⟩
  have pg := (particle_primitive_label w kc two three (F':=G')).mpr ⟨v,second⟩
  have fe := (first e e).mpr ee
  have gv := (second v e).mpr vv
  have de := particle_line_unit_product w kc two three sd fa fe
    (particle_line_unit_product w kc two three sa ff fe fe)
  have wv := particle_line_unit_product w kc two three sw gc gv
    (particle_line_unit_product w kc two three sc gg gv gv)
  have we := (particle_orbit_product_zero w kc two three pg.1 sc sw gc e).mpr
    (.inl ((second e o).mpr ev))
  have dv := (particle_orbit_product_zero w kc two three pf.1 sa sd fa v).mpr
    (.inl ((first v o).mpr (ap_swap w ev am_star_zero)))
  refine ⟨de,we,⟨v,dv,wv⟩,?_,?_⟩
  · rintro ⟨p,ratio⟩
    exact am_one_live w ((am_zero w (ratio v o e dv wv)).mpr (.inr am_refl))
  rintro ⟨p,ratio⟩
  exact am_one_live w ((am_zero w (ratio e o e we de)).mpr (.inr am_refl))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceRealize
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Recover all four classes in one frame, the two motions preserving
    its mixed product, and a genuine superposition in this same frame. -/
theorem particle_trace_realize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) :
    ∃ x H' F' G' A' B' C' D' U' V' W',
      let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
      hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
      hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
      SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
      SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
      ∃ R' S', SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧
        TableAction L R' ∧ TableAction L S' ∧ (¬ Equivalent R' S') ∧
        (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
        (∀ x y, R' x y ↔ S' y x) ∧
        MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
        MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
        (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
        TraceGain Q e o R' S' H' r ∧ TraceGain Q e o R' S' F' e ∧ TraceGain Q e o R' S' G' e ∧
        TraceGain Q e o R' S' A' g ∧ TraceGain Q e o R' S' B' r ∧ TraceGain Q e o R' S' C' g ∧
        TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧ TraceGain Q e o R' S' V' e ∧
        TraceGain Q e o R' S' W' h ∧
        MotionGain Q e o R' D' g ∧ MotionGain Q e o S' D' g ∧
        MotionGain Q e o R' W' g ∧ MotionGain Q e o S' W' g ∧
        D' e e ∧ W' e o ∧ (∃ v, D' v o ∧ W' v e) ∧
        (¬ ∃ p, SectionRatio Q e o D' W' p) ∧ (¬ ∃ p, SectionRatio Q e o W' D' p) ∧
        (∀ p, (∃ J', SectionSpan Q e o (fun _ => True) K J' ∧
          (∃ x z, J' x z ∧ ¬ SameRow Q z o) ∧ TraceGain Q e o R' S' J' p) ↔
          (SameRow Q p r ∨ SameRow Q p g) ∨ (SameRow Q p h ∨ SameRow Q p e)) ∧
        let J' := SectionAdd Q A' B'
        PowerSpace Q e o K r J' ∧ J' e e ∧ (¬ ResolvedLine Q e o K L J') ∧
        (¬ ∃ p, TraceGain Q e o R' S' J' p) ∧
        ∀ x y z i j k d v, R' x y → S' x z → J' x i → J' y j → J' z k →
          IntrinsicSum Q j k d → IntrinsicSum Q i d v → ∀ b, B' x b ↔ am_mul Q e o t b v := by
  obtain ⟨x,H',F',G',A',B',C',D',U',V',W',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb⟩ := particle_line_ten w kc lp two three
  obtain ⟨R',S',test,dual,cl,dl,back,inv,ne,fr,gr,fs,gs,unique⟩ :=
    particle_factor_complete w kc lp two three pair hb.1.1 fg ph
  obtain ⟨th,tf,tg,ta,tb,tc,td,tu,tv,tw,dr,ds,wr,ws⟩ := particle_trace_lines w kc two three neg opp ph
    fr gr fs gs all hh.1.1 hf.1.1 hg.1.1 ha.1.1 hb.1.1 hc.1.1 ff fg gg fa fb gc gb
  obtain ⟨power,live,unresolved,mixed⟩ := particle_trace_oblique w kc lp two three neg
    pair first ha.1 hb.1 ff fg test.1 dual.1 ta tb
  obtain ⟨de,we,axis,dw,wd⟩ := particle_trace_cubes w kc lp two three pair first
    ha.1.1 hc.1.1 hd.1.1 hw.1.1 ff gg fa gc
  refine ⟨x,H',F',G',A',B',C',D',U',V',W',pair,first,all,hh,hf,hg,ha,hb,hc,hd,hu,hv,hw,
    ff,fg,gg,fa,fb,fc,gc,ga,gb,R',S',test,dual,cl,dl,ne,back,inv,fr,gr,fs,gs,unique,
    th,tf,tg,ta,tb,tc,td,tu,tv,tw,dr,ds,wr,ws,de,we,axis,dw,wd,?_,power,live,unresolved,mixed,
    particle_trace_extract w kc two three neg hb.1.1 ta tb⟩
  refine particle_trace_exact w kc lp two three neg opp test.1 dual.1 back inv (x:=x) ?_
  intro p atRow
  rcases atRow with (pr|pg)|(ph'|pe)
  · exact ⟨H',hh.1.1,hh.2.2,particle_trace_row w th pr⟩
  · exact ⟨A',ha.1.1,ha.2.2,particle_trace_row w ta pg⟩
  · exact ⟨D',hd.1.1,hd.2.2,particle_trace_row w td ph'⟩
  exact ⟨F',hf.1.1,hf.2.2,particle_trace_row w tf pe⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTraceReturn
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- With exactly the polar input, the same three measures the phase
    gap, counts projection positions, and recovers the mixed square. -/
theorem particle_trace_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=

      ∃ r t s g h,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧ am_mul Q e o t t s ∧
      (∀ i j, ProjectionCensus Q e o r i j ↔ SameRow Q i t ∧ SameRow Q j s) ∧
      (∀ c, ReportRectangle Q e o r r c ↔ SameRow Q c s) ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      ((¬ SameRow Q r g) ∧ (¬ SameRow Q h e) ∧ (¬ SameRow Q r h) ∧
        (¬ SameRow Q r e) ∧ (¬ SameRow Q g h) ∧ (¬ SameRow Q g e)) ∧
      (∀ R' S', TableAction K R' → TableAction K S' →
        (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) →
        (∀ x y, R' x y ↔ S' y x) ∧
        (∀ F' p, TraceGain Q e o R' S' F' p ↔ TraceGain Q e o S' R' F' p) ∧
        ∀ F', SectionSpan Q e o (fun _ => True) K F' →
          (∀ p, TraceGain Q e o R' S' F' p → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
            (SameRow Q p r ∨ SameRow Q p g) ∨ (SameRow Q p h ∨ SameRow Q p e)) ∧
          ∃ A' B' C' D', TraceParts Q e o r g h K R' S' F' A' B' C' D' ∧
            ∀ U' V' W' Z', TraceParts Q e o r g h K R' S' F' U' V' W' Z' →
              Equivalent A' U' ∧ Equivalent B' V' ∧ Equivalent C' W' ∧ Equivalent D' Z') ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        am_star Q e o a b ∧ Critical Q e o a ∧ Critical Q e o b ∧ (¬ SameRow Q a b) ∧
        (∃ d, IntrinsicSum Q b d a ∧ NormAt Q e o d t) ∧
        ∃ x H' F' G' A' B' C' D' U' V' W',
          let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
          PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
          (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
          hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
          hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
          SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
          SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
          SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' ∧
          ∃ R' S', SplitMotion Q K B' R' ∧ SplitMotion Q K B' S' ∧
            TableAction L R' ∧ TableAction L S' ∧ (¬ Equivalent R' S') ∧
            (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
            (∀ x y, R' x y ↔ S' y x) ∧
            MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b ∧
            MotionGain Q e o S' F' b ∧ MotionGain Q e o S' G' a ∧
            (∀ T', SplitMotion Q K B' T' → Equivalent T' R' ∨ Equivalent T' S') ∧
            TraceGain Q e o R' S' H' r ∧ TraceGain Q e o R' S' F' e ∧ TraceGain Q e o R' S' G' e ∧
            TraceGain Q e o R' S' A' g ∧ TraceGain Q e o R' S' B' r ∧ TraceGain Q e o R' S' C' g ∧
            TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧ TraceGain Q e o R' S' V' e ∧
            TraceGain Q e o R' S' W' h ∧
            MotionGain Q e o R' D' g ∧ MotionGain Q e o S' D' g ∧
            MotionGain Q e o R' W' g ∧ MotionGain Q e o S' W' g ∧
            D' e e ∧ W' e o ∧ (∃ v, D' v o ∧ W' v e) ∧
            (¬ ∃ p, SectionRatio Q e o D' W' p) ∧ (¬ ∃ p, SectionRatio Q e o W' D' p) ∧
            (∀ p, (∃ J', SectionSpan Q e o (fun _ => True) K J' ∧
              (∃ x z, J' x z ∧ ¬ SameRow Q z o) ∧ TraceGain Q e o R' S' J' p) ↔
              (SameRow Q p r ∨ SameRow Q p g) ∨ (SameRow Q p h ∨ SameRow Q p e)) ∧
            let J' := SectionAdd Q A' B'
            PowerSpace Q e o K r J' ∧ J' e e ∧ (¬ ResolvedLine Q e o K L J') ∧
            (¬ ∃ p, TraceGain Q e o R' S' J' p) ∧
            ∀ x y z i j k d v, R' x y → S' x z → J' x i → J' y j → J' z k →
              IntrinsicSum Q j k d → IntrinsicSum Q i d v → ∀ b, B' x b ↔ am_mul Q e o t b v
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
  have ct := rc_succ (rc_succ (count_one w) two) three
  have cr := rc_succ (count_one w) two
  obtain ⟨s,tt,_⟩ := am_total w (am_star_axis w (rc_self w ct)) t
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨h,opp⟩ := (an_group w).reversible.onto r o
  refine ⟨r,t,s,g,h,two,three,tt,
    (fun _ _ => thermal_census_shape w cr (an_swap w three) tt),
    (fun _ => particle_rectangle w cr cr three three tt),neg,opp,
    particle_trace_distinct w two three neg opp,
    particle_trace_all w kc lp two three neg opp,sixth_pair w,?_⟩
  intro a b ph
  obtain ⟨star,ca,cb,diff,_⟩ := particle_factor_six w ph
  obtain ⟨d,bd,norm,_⟩ := particle_factor_gap w kc lp two three ph
  exact ⟨star,ca,cb,diff,⟨d,bd,norm⟩,particle_trace_realize w kc lp two three neg opp ph⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointLow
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Constants contribute twice to the trace. A first-order reading pairs
    with a fixed label, so adding the two images recovers the input reading.
    These conclusions need only the sum law for the two motions. -/
theorem particle_joint_low (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (_lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (_ck : TableAction K R') (_dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) :
    (∀ F', PowerSpace Q e o K o F' → TraceGain Q e o R' S' F' r) ∧
    (∀ F', PowerSpace Q e o K e F' → TraceGain Q e o R' S' F' e) := by
  constructor
  · intro F' pf x y z a b c d _ _ fa fb fc sum
    obtain ⟨i,_,same⟩ := (particle_block_complete w kc two three pf.1).1 pf.2
    have ia := same x a fa
    have ba := am_trans (am_rev (same y b fb)) ia
    have ca := am_trans (am_rev (same z c fc)) ia
    exact (ri_double w two).mpr ((ag_rows w ba ca am_refl).mp sum)
  intro F' pf x y z a b c d xy xz fa fb fc sum
  obtain ⟨i,label⟩ := (particle_primitive_label w kc two three).mp pf
  have xd := ap_add w ((label y b).mp fb) ((label z c).mp fc) (back x y z xy xz) sum
  exact am_move w am_one_left am_refl am_refl (ap_unique w ((label x a).mp fa) xd)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointPower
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The trace of the sum at the two images splits into the two
    gains acting on the readings at the common starting point. -/
theorem particle_joint_read (w : rw_marked Q e o f M D₀ P)
    (eq : Equivalent F' (SectionAdd Q A' B'))
    (ga : TraceGain Q e o R' S' A' k) (gb : TraceGain Q e o R' S' B' l)
    (xy : R' x y) (xz : S' x z) (ax : A' x a) (bx : B' x b)
    (fy : F' y u) (fz : F' z v) (uv : IntrinsicSum Q u v p) :
    ∃ c d, am_mul Q e o k a c ∧ am_mul Q e o l b d ∧ IntrinsicSum Q c d p := by
  obtain ⟨i,j,ay,by',ij⟩ := (eq y u).mp fy
  obtain ⟨m,n,az,bz,mn⟩ := (eq z v).mp fz
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,im⟩ := add i m
  obtain ⟨d,jn⟩ := add j n
  exact ⟨c,d,ga x y z a i m c xy xz ax ay az im,gb x y z b j n d xy xz bx by' bz jn,
    raq_medial w ij mn im jn uv⟩


/-- Scalar displacement commutes with each motion. Hence the sum
    and the trace of the sum both scale by the original power.
    Distinct gains determine the two scaled readings separately,
    including when the displacement is zero. -/
theorem particle_joint_inherit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S') (diff : ¬ SameRow Q k l)
    (pf : PowerSpace Q e o K j F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (eq : Equivalent F' (SectionAdd Q A' B'))
    (ga : TraceGain Q e o R' S' A' k) (gb : TraceGain Q e o R' S' B' l) :
    PowerSpace Q e o K j A' ∧ PowerSpace Q e o K j B' := by
  have add := (an_group w).reversible.toProbeSum.total
  have both : ∀ {s x x' a b}, am_mul Q e o s x x' → A' x a → B' x b →
      ∃ m c d, rpow_at Q e o s j m ∧ am_mul Q e o m a c ∧ am_mul Q e o m b d ∧
        A' x' c ∧ B' x' d := by
    intro s x x' a b sx ax bx
    obtain ⟨f₀,ab⟩ := add a b
    obtain ⟨m,f₁,pow,mf,fx'⟩ := pf.2 s x x' f₀ sx ((eq x f₀).mpr ⟨a,b,ax,bx,ab⟩)
    obtain ⟨c,d,ax',bx',cd⟩ := (eq x' f₁).mp fx'
    obtain ⟨y,xy⟩ := ck.total x
    obtain ⟨z,xz⟩ := dk.total x
    obtain ⟨y',xy'⟩ := ck.total x'
    obtain ⟨z',xz'⟩ := dk.total x'
    have sy := (hs_action_linear w kc lp ck).2.2.2 xy xy' sx
    have sz := (hs_action_linear w kc lp dk).2.2.2 xz xz' sx
    have gain := particle_power_gain w pf.2 pow
    obtain ⟨u,fy⟩ := (particle_span w kc two three pf.1 y).1
    obtain ⟨v,fz⟩ := (particle_span w kc two three pf.1 z).1
    obtain ⟨_,mu,fy'⟩ := gain y y' u sy fy
    obtain ⟨_,mv,fz'⟩ := gain z z' v sz fz
    obtain ⟨p,uv⟩ := add u v
    have rm := ad_axis w mf
    obtain ⟨_,mp,_⟩ := am_total w rm p
    obtain ⟨i,n,ka,lb,sum⟩ := particle_joint_read w eq ga gb xy xz ax bx fy fz uv
    obtain ⟨_,_,kc',ld,sum'⟩ := particle_joint_read w eq ga gb xy' xz' ax' bx' fy' fz'
      (ag_distrib w uv mu mv mp)
    obtain ⟨_,ma,_⟩ := am_total w rm a
    obtain ⟨_,mb,_⟩ := am_total w rm b
    obtain ⟨_,mi,_⟩ := am_total w rm i
    obtain ⟨_,mn,_⟩ := am_total w rm n
    obtain ⟨ac,bd⟩ := particle_trace_cancel w diff (raq_cross w ma ka mi)
      (raq_cross w mb lb mn) kc' ld (ag_distrib w ab ma mb mf) cd (ag_distrib w sum mi mn mp) sum'
    exact ⟨m,c,d,pow,am_move w ma am_refl am_refl ac,am_move w mb am_refl am_refl bd,ax',bx'⟩
  refine ⟨⟨sa,?_⟩,⟨sb,?_⟩⟩
  · intro s x y a sx ax
    obtain ⟨_,bx⟩ := (particle_span w kc two three sb x).1
    obtain ⟨m,c,_,pow,ma,_,ay,_⟩ := both sx ax bx
    exact ⟨m,c,pow,ma,ay⟩
  intro s x y b sx bx
  obtain ⟨_,ax⟩ := (particle_span w kc two three sa x).1
  obtain ⟨m,_,d,pow,_,mb,_,by'⟩ := both sx ax bx
  exact ⟨m,d,pow,mb,by'⟩


/-- The trace splitting stays within each scaling order. Reversal
    fixes the quadratic sections and negates the cubic sections,
    selecting the corresponding pair of gains in each case. -/
theorem particle_joint_power (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x) :
    (∀ F', PowerSpace Q e o K r F' →
      ∃ A' B', PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
        Equivalent F' (SectionAdd Q A' B') ∧ TraceGain Q e o R' S' A' r ∧ TraceGain Q e o R' S' B' g) ∧
    (∀ F', PowerSpace Q e o K t F' →
      ∃ A' B', PowerSpace Q e o K t A' ∧ PowerSpace Q e o K t B' ∧
        Equivalent F' (SectionAdd Q A' B') ∧ TraceGain Q e o R' S' A' h ∧ TraceGain Q e o R' S' B' e) := by
  obtain ⟨rg,he,_⟩ := particle_trace_distinct w two three neg opp
  have gg := sign_unit w neg
  have axis := ad_axis w gg
  have sq := rpow_succ (rpow_one w axis) two gg
  have cube := rpow_succ sq three (am_one_right w axis)
  constructor
  · intro F' pf
    obtain ⟨A',B',sa,sb,eq,ga,gb⟩ := particle_trace_split w kc two three ck dk back inv
      neg am_one_left neg two pf.1 (particle_power_gain w pf.2 sq)
    obtain ⟨pa,pb⟩ := particle_joint_inherit w kc lp two three ck dk rg pf sa sb eq ga gb
    exact ⟨A',B',pa,pb,eq,ga,gb⟩
  intro F' pf
  obtain ⟨A',B',sa,sb,eq,ga,gb⟩ := particle_trace_split w kc two three ck dk back inv
    neg gg (an_swap w neg) (particle_trace_twice w neg two opp) pf.1 (particle_power_gain w pf.2 cube)
  obtain ⟨pa,pb⟩ := particle_joint_inherit w kc lp two three ck dk he pf sa sb eq ga gb
  exact ⟨A',B',pa,pb,eq,ga,gb⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointRead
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Compare an arbitrary scaling order and two-motion response on
    the very same graph. There are no designated values or axes. -/
def JointMode (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (R' S' : X → X → Prop) (j p : X) (F' : X → X → Prop) : Prop :=
  PowerSpace Q e o K j F' ∧ TraceGain Q e o R' S' F' p


/-- Record a proposed sum. Only the six equations and graph equality
    are tested. No particular construction of any component is required. -/
def JointParts (Q : X → X → Prop) (e o r t g h : X) (K : X → X → X → Prop)
    (R' S' F' A' B' C' D' U' V' : X → X → Prop) : Prop :=
  JointMode Q e o K R' S' o r A' ∧ JointMode Q e o K R' S' e e B' ∧
  JointMode Q e o K R' S' r r C' ∧ JointMode Q e o K R' S' r g D' ∧
  JointMode Q e o K R' S' t h U' ∧ JointMode Q e o K R' S' t e V' ∧
  Equivalent F' (SectionAdd Q (SectionAdd Q A' (SectionAdd Q C' D'))
    (SectionAdd Q B' (SectionAdd Q U' V')))


theorem particle_joint_add
    (ab : Equivalent A' B') (cd : Equivalent C' D') :
    Equivalent (SectionAdd Q A' C') (SectionAdd Q B' D') := by
  intro x z
  constructor
  · rintro ⟨a,b,ax,cx,sum⟩
    exact ⟨a,b,(ab x a).mp ax,(cd x b).mp cx,sum⟩
  rintro ⟨a,b,bx,dx,sum⟩
  exact ⟨a,b,(ab x a).mpr bx,(cd x b).mpr dx,sum⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointSplit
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The former four scaling components can be resolved simultaneously
    without imposing a scalar response on the original reading. -/
theorem particle_joint_split (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (sf : SectionSpan Q e o (fun _ => True) K F') :
    ∃ A' B' C' D' U' V', JointParts Q e o r t g h K R' S' F' A' B' C' D' U' V' := by
  obtain ⟨A',B',G',H',sa,sb,sg,sh,pa,pb,pg,ph,_,sum,_⟩ :=
    (particle_direct_sum w kc two three).1 F' sf
  obtain ⟨zero,one⟩ := particle_joint_low w kc lp two three ck dk back
  obtain ⟨square,cube⟩ := particle_joint_power w kc lp two three neg opp ck dk back inv
  obtain ⟨C',D',pc,pd,cd,gc,gd⟩ := square G' ⟨sg,pg⟩
  obtain ⟨U',V',pu,pv,uv,gu,gv⟩ := cube H' ⟨sh,ph⟩
  have a : PowerSpace Q e o K o A' := ⟨sa,pa⟩
  have b : PowerSpace Q e o K e B' := ⟨sb,pb⟩
  refine ⟨A',B',C',D',U',V',⟨a,zero _ a⟩,⟨b,one _ b⟩,
    ⟨pc,gc⟩,⟨pd,gd⟩,⟨pu,gu⟩,⟨pv,gv⟩,?_⟩
  have ac := particle_joint_add (Q:=Q) (A':=A') (B':=A') (fun _ _ => Iff.rfl) cd
  have bu := particle_joint_add (Q:=Q) (A':=B') (B':=B') (fun _ _ => Iff.rfl) uv
  intro x z
  have same := particle_joint_add (Q:=Q) ac bu x z
  exact ⟨fun fx => same.mp ((sum x z).mp fx),fun hx => (sum x z).mpr (same.mpr hx)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointUnique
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A sum of four orders has exactly those scaling coefficients on every
    ray. In particular a competing sum need not supply a ray certificate. -/
theorem particle_joint_ray (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pa : PowerSpace Q e o K o A') (pb : PowerSpace Q e o K e B')
    (pc : PowerSpace Q e o K r C') (pd : PowerSpace Q e o K t D')
    (eq : Equivalent F' (SectionAdd Q (SectionAdd Q A' C') (SectionAdd Q B' D'))) :
    RayParts Q e o F' A' B' C' D' := by
  obtain ⟨G',sg,parts⟩ := (particle_direct_sum w kc two three).2 A' B' C' D'
    pa.1 pb.1 pc.1 pd.1 pa.2 pb.2 pc.2 pd.2
  have sum := particle_parts_sum w kc two three sg pa.1 pb.1 pc.1 pd.1 parts
  intro x a b c d law
  exact parts x a b c d (fun s y z sy gy => law s y z sy ((eq y z).mpr ((sum y z).mp gy)))


/-- Compare arbitrary proposed sums first by scaling, then by both
    neighbors at once. Agreement holds separately in all six slots. -/
theorem particle_joint_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (left : JointParts Q e o r t g h K R' S' F' A' B' C' D' U' V')
    (right : JointParts Q e o r t g h K R' S' F' G' H' I' J' W' Z') :
    Equivalent A' G' ∧ Equivalent B' H' ∧ Equivalent C' I' ∧ Equivalent D' J' ∧
      Equivalent U' W' ∧ Equivalent V' Z' := by
  obtain ⟨pa,pb,pc,pd,pu,pv,eq⟩ := left
  obtain ⟨pg,ph,pi,pj,pw,pz,sum⟩ := right
  have square := (particle_power_space w kc lp r).2.1.2
  have cube := (particle_power_space w kc lp t).2.1.2
  have cd := square _ _ pc.1 pd.1
  have ij := square _ _ pi.1 pj.1
  have uv := cube _ _ pu.1 pv.1
  have wz := cube _ _ pw.1 pz.1
  obtain ⟨ag,bh,sq,cb⟩ := particle_parts_unique w kc two three sf
    pa.1.1 pb.1.1 cd.1 uv.1 pg.1.1 ph.1.1 ij.1 wz.1
    (particle_joint_ray w kc two three pa.1 pb.1 cd uv eq)
    (particle_joint_ray w kc two three pg.1 ph.1 ij wz sum)
  obtain ⟨rg,he,_⟩ := particle_trace_distinct w two three neg opp
  obtain ⟨ci,dj⟩ := particle_trace_unique w kc two three ck dk rg cd.1
    pc.1.1 pd.1.1 pi.1.1 pj.1.1 (fun _ _ => Iff.rfl) sq pc.2 pd.2 pi.2 pj.2
  exact ⟨ag,bh,ci,dj,particle_trace_unique w kc two three ck dk he uv.1
    pu.1.1 pv.1.1 pw.1.1 pz.1.1 (fun _ _ => Iff.rfl) cb pu.2 pv.2 pw.2 pz.2⟩


theorem particle_joint_decompose (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x) :
    ∀ F', SectionSpan Q e o (fun _ => True) K F' →
      ∃ A' B' C' D' U' V', JointParts Q e o r t g h K R' S' F' A' B' C' D' U' V' ∧
        ∀ G' H' I' J' W' Z', JointParts Q e o r t g h K R' S' F' G' H' I' J' W' Z' →
          Equivalent A' G' ∧ Equivalent B' H' ∧ Equivalent C' I' ∧ Equivalent D' J' ∧
          Equivalent U' W' ∧ Equivalent V' Z' := by
  intro F' sf
  obtain ⟨A',B',C',D',U',V',parts⟩ := particle_joint_split w kc lp two three neg opp ck dk back inv sf
  exact ⟨A',B',C',D',U',V',parts,
    fun _ _ _ _ _ _ other => particle_joint_unique w kc lp two three neg opp ck dk sf parts other⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointScalar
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The two scalar phases give actual motions satisfying the same
    complementary sum as the two motions on distinct directions. -/
theorem particle_joint_scalar_actions (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ph : SixthPair Q e o a b) :
    TableAction K (am_mul Q e o a) ∧ TableAction K (am_mul Q e o b) ∧
    ∀ x y z, am_mul Q e o a x y → am_mul Q e o b x z → IntrinsicSum Q y z x := by
  have star := (particle_factor_six w ph).1
  exact ⟨(hs_phase_central w kc lp star ph.2.2 (R:=am_mul Q e o a) (fun _ _ => Iff.rfl)).1,
    (hs_phase_central w kc lp (am_star_rev w star) (am_reverse w ph.2.2)
      (R:=am_mul Q e o b) (fun _ _ => Iff.rfl)).1,
    fun _ _ _ ax bx => ad_right w (an_group w) ph.2.1 ax bx am_one_left⟩


/-- Homogeneity determines the gain of a scalar motion on every output. -/
theorem particle_joint_scalar_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (eq : Equivalent R' (am_mul Q e o a))
    (pf : PowerSpace Q e o K j F') (pow : rpow_at Q e o a j p) :
    MotionGain Q e o R' F' p := by
  intro x y u v xy fx fy
  obtain ⟨z,pz,fz⟩ := particle_power_gain w pf.2 pow x y u ((eq x y).mp xy) fx
  exact am_move w pz am_refl am_refl (particle_section_single w kc two three pf.1 fz fy)


theorem particle_joint_scalar_linear (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : SixthPair Q e o a b) (pf : PowerSpace Q e o K e F') :
    MotionGain Q e o (am_mul Q e o a) F' a :=
  particle_joint_scalar_gain w kc two three (R':=am_mul Q e o a) (a:=a)
    (fun _ _ => Iff.rfl) pf (rpow_one w (ad_axis w ph.2.2))


/-- If one motion is scalar, its inverse is forced on the whole plane.
    All quadratics then have the negative unit response and all cubics
    have twice that response, independently of their coefficients. -/
theorem particle_joint_scalar (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (eq : Equivalent R' (am_mul Q e o a)) :
    Equivalent S' (am_mul Q e o b) ∧
      (∀ F', PowerSpace Q e o K r F' → TraceGain Q e o R' S' F' g) ∧
      (∀ F', PowerSpace Q e o K t F' → TraceGain Q e o R' S' F' h) := by
  obtain ⟨ak,bk,sum⟩ := particle_joint_scalar_actions w kc lp ph
  have inv := particle_factor_inverse w kc lp ck dk back
  have other := particle_factor_inverse w kc lp ak bk sum
  have dual : Equivalent S' (am_mul Q e o b) :=
    fun x y => (inv y x).symm.trans ((eq y x).trans (other y x))
  have rev := sixth_reverse w ph
  obtain ⟨m,bm,aa,am⟩ := particle_trace_phase w ph neg
  obtain ⟨n,an',bb,bn⟩ := particle_trace_phase w rev neg
  have sqA := rpow_succ (rpow_one w rev.1) two aa
  have sqB := rpow_succ (rpow_one w ph.1) two bb
  obtain ⟨_,mn⟩ := (an_group w).reversible.toProbeSum.total m n
  have mg := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w bm an' rev.2.1 mn) neg)).mp mn
  refine ⟨dual,?_,?_⟩
  · intro F' pf
    exact particle_trace_gain_add w (particle_joint_scalar_gain w kc two three eq pf sqA)
      (particle_joint_scalar_gain w kc two three dual pf sqB) mg
  intro F' pf
  exact particle_trace_gain_add w (particle_joint_scalar_gain w kc two three eq pf (rpow_succ sqA three am))
    (particle_joint_scalar_gain w kc two three dual pf (rpow_succ sqB three bn))
    (particle_trace_twice w neg two opp)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointEigen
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- With u, v and c the readings on three consecutive points,
    c + u = v. Subtracting b times the preceding reading leaves
    a quantity that is multiplied by a at the next point. -/
theorem particle_joint_eigen_step (w : rw_marked Q e o f M D₀ P)
    (ph : SixthPair Q e o a b) (bd : IntrinsicSum Q b d o)
    (cu : IntrinsicSum Q c u v) (du : am_mul Q e o d u i) (dv : am_mul Q e o d v j)
    (vi : IntrinsicSum Q v i s) (cj : IntrinsicSum Q c j t) :
    am_mul Q e o a s t := by
  have ra := ad_axis w ph.2.2
  obtain ⟨_,ad,_⟩ := am_total w ra d
  have neg := ag_distrib w bd ph.2.2 ad (am_zero_right w ra)
  obtain ⟨_,av,_⟩ := am_total w ra v
  obtain ⟨_,ai,_⟩ := am_total w ra i
  obtain ⟨_,as',_⟩ := am_total w ra s
  have um := (an_left w neg).mp (am_compose w ad du ai)
  have vj := ad_right w (an_group w) (ro_back w ph.2.1 bd) am_one_left dv av
  have sum := defect_assoc w (an_swap w vj) (ro_back w cu um) (an_swap w cj)
  exact am_move w as' am_refl am_refl ((an_group w).single (ag_distrib w vi av ai as') sum)


/-- Test a first-order reading against one phase. If the difference
    vanishes everywhere the original reading has that phase. Otherwise
    the difference itself is a live reading with the reciprocal phase. -/
theorem particle_joint_eigen (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : SixthPair Q e o a b)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (pf : PowerSpace Q e o K e F') :
    MotionGain Q e o R' F' b ∨ ∃ G', PowerSpace Q e o K e G' ∧
      (∃ x z, G' x z ∧ ¬ SameRow Q z o) ∧ MotionGain Q e o R' G' a := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have space := particle_power_space w kc lp e
  obtain ⟨H',hp,pull⟩ := particle_space_pull space ck ((hs_same_group sol _).2.mp ck) pf
  have law := an_group w
  obtain ⟨d,bd⟩ := law.reversible.onto b o
  have rd := am_closed w (sixth_square w ph bd) (ad_axis w ph.2.2)
  let G' := SectionAdd Q H' (SectionScale Q e o d F')
  have pg : PowerSpace Q e o K e G' := space.2.1.2 _ _ hp (space.2.1.1 d F' rd pf)
  have eval : ∀ {x y u v}, R' x y → F' x u → F' y v →
      ∃ i s, am_mul Q e o d u i ∧ IntrinsicSum Q v i s ∧ G' x s := by
    intro x y u v xy fx fy
    obtain ⟨i,du,_⟩ := am_total w rd u
    obtain ⟨s,vi⟩ := law.reversible.toProbeSum.total v i
    exact ⟨i,s,du,vi,v,i,(pull x y v xy).mpr fy,⟨u,fx,du⟩,vi⟩
  obtain ⟨p,label⟩ := (particle_primitive_label w kc two three).mp pg
  rcases ro_cases w p with po|np
  · refine .inl ?_
    intro x y u v xy fx fy
    obtain ⟨_,s,du,vi,gx⟩ := eval xy fx fy
    have blank := ap_compat w (ap_null w (ra_origin w) x) am_refl (am_rev po) am_refl
    have so := ap_unique w ((label x s).mp gx) blank
    obtain ⟨_,bu,_⟩ := am_total w ph.1 u
    have sum := ad_right w law bd bu du am_zero_left
    exact am_move w bu am_refl am_refl (an_unique w (an_swap w sum)
      (an_swap w ((ag_rows w am_refl am_refl so).mp vi)))
  obtain ⟨m,pp,_⟩ := ap_total w p p
  refine .inr ⟨G',pg,⟨p,m,(label p m).mpr pp,fun mo => np ((ah_anisotropic w pp).mp mo)⟩,?_⟩
  intro x y s n xy gx gy
  obtain ⟨z,zy⟩ := dk.onto y
  have yz := (inv y z).mpr zy
  obtain ⟨u,fx⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨v,fy⟩ := (particle_span w kc two three pf.1 y).1
  obtain ⟨c,fz⟩ := (particle_span w kc two three pf.1 z).1
  obtain ⟨_,_,du,vi,gs⟩ := eval xy fx fy
  obtain ⟨_,_,dv,cj,gn⟩ := eval yz fy fz
  obtain ⟨_,first⟩ := (particle_primitive_label w kc two three).mp pf
  obtain ⟨_,sum⟩ := law.reversible.toProbeSum.total c u
  have yv := ap_add w ((first z c).mp fz) ((first x u).mp fx) (back y z x yz ((inv x y).mp xy)) sum
  have cu := (ag_rows w am_refl am_refl (ap_unique w yv ((first y v).mp fy))).mp sum
  exact am_move w (particle_joint_eigen_step w ph bd cu du dv vi cj) am_refl
    (particle_section_single w kc two three pg.1 gs gx) (particle_section_single w kc two three pg.1 gn gy)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointProduct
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The two reciprocal first-order responses produce a fixed quadratic.
    No normalization of the factors is needed. If each vanishes where
    the other is live, their two inputs add to a common live input. -/
theorem particle_joint_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : SixthPair Q e o a b)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (lf : ∃ x z, F' x z ∧ ¬ SameRow Q z o) (lg : ∃ x z, G' x z ∧ ¬ SameRow Q z o)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b) :
    ∃ H', PowerSpace Q e o K r H' ∧ H' o o ∧
      (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧ SectionMove R' H' H' := by
  obtain ⟨H',ph',prod⟩ := particle_product_make w kc two three pf pg
  obtain ⟨u,first⟩ := (particle_primitive_label w kc two three).mp pf
  obtain ⟨v,second⟩ := (particle_primitive_label w kc two three).mp pg
  have ho := (particle_orbit_product_zero w kc two three pf.1 pg.1 ph'.1 prod o).mpr
    (.inl ((first o o).mpr (ap_zero w u)))
  refine ⟨H',ph',ho,?_,?_⟩
  · have live : ∀ x i j, F' x i → G' x j → (¬ SameRow Q i o) → (¬ SameRow Q j o) →
        ∃ z, H' x z ∧ ¬ SameRow Q z o := by
      intro x i j fi gj ni nj
      obtain ⟨z,hz⟩ := (particle_span w kc two three ph'.1 x).1
      exact ⟨z,hz,aq_live w (prod x i j z fi gj hz) ni nj⟩
    obtain ⟨x,i,fx,ni⟩ := lf
    obtain ⟨y,j,gy,nj⟩ := lg
    obtain ⟨p,gx⟩ := (particle_span w kc two three pg.1 x).1
    rcases ro_cases w p with po|np
    · obtain ⟨q,fy⟩ := (particle_span w kc two three pf.1 y).1
      rcases ro_cases w q with qo|nq
      · obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
        have iq : IntrinsicSum Q i q i := (rc_add_zero w qo).mpr am_refl
        have jp : IntrinsicSum Q j p j := (rc_add_zero w po).mpr am_refl
        have fz := (first z i).mpr (ap_add w ((first x i).mp fx) ((first y q).mp fy) xy iq)
        have gz := (second z j).mpr
          (ap_add w ((second x p).mp gx) ((second y j).mp gy) xy (an_swap w jp))
        exact ⟨z,live z i j fz gz ni nj⟩
      exact ⟨y,live y q j fy gy nq nj⟩
    exact ⟨x,live x i p fx gx ni np⟩
  have gain := particle_trace_gain_product w kc two three pf.1 pg.1 prod fr gr ph.2.2
  intro x y xy z
  constructor
  · intro hx
    obtain ⟨i,hy⟩ := (particle_span w kc two three ph'.1 y).1
    exact particle_section_rows w kc ph'.1 hy
      (am_congr w (gain x y z i xy hx hy) am_one_left am_refl am_refl)
  intro hy
  obtain ⟨i,hx⟩ := (particle_span w kc two three ph'.1 x).1
  exact particle_section_rows w kc ph'.1 hx
    (am_congr w am_one_left (gain x y i z xy hx hy) am_refl am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointBranch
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- If both marked linear readings have the second phase, it acts
    on the entire plane. Otherwise a live first-phase reading exists. -/
theorem particle_joint_branch (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : SixthPair Q e o a b)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x) :
    Equivalent R' (am_mul Q e o b) ∨
    ∃ F', PowerSpace Q e o K e F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧ MotionGain Q e o R' F' a := by
  obtain ⟨_,F',G',pair,_,_,_,_,pf,_,pg,_⟩ := particle_line_basis w kc lp two three
  rcases particle_joint_eigen w kc lp two three ph ck dk back inv pf with fr|found
  · rcases particle_joint_eigen w kc lp two three ph ck dk back inv pg with gr|found
    · have rev := sixth_reverse w ph
      have cb := (particle_joint_scalar_actions w kc lp rev).1
      exact .inl (particle_factor_unique w kc lp pair ck cb fr gr
        (particle_joint_scalar_linear w kc two three rev pf)
        (particle_joint_scalar_linear w kc two three rev pg) am_refl am_refl)
    exact .inr found
  exact .inr found


/-- A complementary pair is either scalar or it supplies both live
    eigen-readings. Their nonblank product is fixed without specifying
    any frame or reference section to be preserved. -/
theorem particle_joint_alternative (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : SixthPair Q e o a b)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) :
    (Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) ∨ ∃ H', PowerSpace Q e o K r H' ∧ H' o o ∧
      (∃ x z, H' x z ∧ ¬ SameRow Q z o) ∧ SectionMove R' H' H' := by
  have inv := particle_factor_inverse w kc lp ck dk back
  rcases particle_joint_branch w kc lp two three ph ck dk back inv with eq|⟨F',pf,lf,fr⟩
  · exact .inl (.inr eq)
  rcases particle_joint_branch w kc lp two three (sixth_reverse w ph) ck dk back inv with eq|⟨G',pg,lg,gr⟩
  · exact .inl (.inl eq)
  exact .inr (particle_joint_product w kc two three ph pf pg lf lg fr gr)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointOnly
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A single nonzero output detects both labels, allowing different
    representatives in the two tests. -/
theorem particle_joint_indices (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S')
    (jm : JointMode Q e o K R' S' j p F') (other : JointMode Q e o K R' S' n q F')
    (live : (∃ x z, F' x z ∧ ¬ SameRow Q z o)) :
    SameRow Q j n ∧ SameRow Q p q := by
  obtain ⟨x,a,ax,nz⟩ := live
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨z,xz⟩ := dk.total x
  obtain ⟨b,by'⟩ := (particle_span w kc two three jm.1.1 y).1
  obtain ⟨c,cz⟩ := (particle_span w kc two three jm.1.1 z).1
  obtain ⟨d,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  exact ⟨particle_order_separate w kc two three jm.1 other.1 ax nz,
    particle_action_cancel w nz (jm.2 x y z a b c d xy xz ax by' cz bc)
      (other.2 x y z a b c d xy xz ax by' cz bc)⟩


theorem particle_joint_row (w : rw_marked Q e o f M D₀ P)
    (jm : JointMode Q e o K R' S' n q F') (jn : SameRow Q j n) (pq : SameRow Q p q) :
    JointMode Q e o K R' S' j p F' :=
  ⟨⟨jm.1.1,particle_power_rows w jm.1.2 (am_rev jn)⟩,particle_trace_row w jm.2 pq⟩


/-- Only six pairs survive the two measurements on a live section.
    No definite-axis hypothesis enters this argument. -/
theorem particle_joint_only (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (jm : JointMode Q e o K R' S' j p F') (live : (∃ x z, F' x z ∧ ¬ SameRow Q z o)) :
    (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
      (SameRow Q j r ∧ (SameRow Q p r ∨ SameRow Q p g)) ∨
      (SameRow Q j t ∧ (SameRow Q p h ∨ SameRow Q p e)) := by
  have order : SectionOrder Q e o K j := ⟨F',jm.1.1,live,jm.1.2⟩
  have convert : ∀ i, SameRow Q j i → PowerSpace Q e o K i F' :=
    fun _ ji => ⟨jm.1.1,particle_power_rows w jm.1.2 ji⟩
  obtain ⟨zero,one⟩ := particle_joint_low w kc lp two three ck dk back
  obtain ⟨square,cube⟩ := particle_joint_power w kc lp two three neg opp ck dk back inv
  obtain ⟨rg,he,_⟩ := particle_trace_distinct w two three neg opp
  rcases (particle_spectrum w kc two three).mp order with jo|je|jr|jt
  · have po := convert o jo
    exact .inl ⟨jo,(particle_joint_indices w kc two three ck dk jm ⟨po,zero _ po⟩ live).2⟩
  · have pe := convert e je
    exact .inr (.inl ⟨je,(particle_joint_indices w kc two three ck dk jm ⟨pe,one _ pe⟩ live).2⟩)
  · obtain ⟨_,_,pa,pb,eq,ga,gb⟩ := square F' (convert r jr)
    obtain ⟨x,z,fx,nz⟩ := live
    exact .inr (.inr (.inl ⟨jr,particle_trace_choice w kc two three ck dk rg jm.1.1
      pa.1 pb.1 eq ga gb jm.2 fx nz⟩))
  obtain ⟨_,_,pa,pb,eq,ga,gb⟩ := cube F' (convert t jt)
  obtain ⟨x,z,fx,nz⟩ := live
  exact .inr (.inr (.inr ⟨jt,particle_trace_choice w kc two three ck dk he jm.1.1
    pa.1 pb.1 eq ga gb jm.2 fx nz⟩))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointFour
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- In the scalar case a single response survives at each order.
    Every order occurs in the same model. -/
theorem particle_joint_four (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (eq : Equivalent R' (am_mul Q e o a)) :
    Equivalent S' (am_mul Q e o b) ∧
    (¬ LiveFamily Q o (JointMode Q e o K R' S' r r)) ∧
    ∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
      (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
      (SameRow Q j r ∧ SameRow Q p g) ∨ (SameRow Q j t ∧ SameRow Q p h) := by
  obtain ⟨rev,square,cube⟩ := particle_joint_scalar w kc lp two three neg opp ph ck dk back eq
  obtain ⟨zero,one⟩ := particle_joint_low w kc lp two three ck dk back
  have classify : ∀ {n q}, (∀ F', PowerSpace Q e o K n F' → TraceGain Q e o R' S' F' q) →
      ∀ {F' j p}, JointMode Q e o K R' S' j p F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
        SameRow Q j n → SameRow Q p q := by
    intro n q gain F' j p jm live jn
    have pn : PowerSpace Q e o K n F' := ⟨jm.1.1,particle_power_rows w jm.1.2 jn⟩
    exact (particle_joint_indices w kc two three ck dk jm ⟨pn,gain F' pn⟩ live).2
  refine ⟨rev,?_,?_⟩
  · rintro ⟨F',x,z,jm,fx,nz⟩
    exact (particle_trace_distinct w two three neg opp).1
      (classify square jm ⟨x,z,fx,nz⟩ am_refl)
  intro j p
  constructor
  · rintro ⟨F',x,z,jm,fx,nz⟩
    have live : (∃ x z, F' x z ∧ ¬ SameRow Q z o) := ⟨x,z,fx,nz⟩
    have ord : SectionOrder Q e o K j := ⟨F',jm.1.1,live,jm.1.2⟩
    rcases (particle_spectrum w kc two three).mp ord with jo|je|jr|jt
    · exact .inl ⟨jo,classify zero jm live jo⟩
    · exact .inr (.inl ⟨je,classify one jm live je⟩)
    · exact .inr (.inr (.inl ⟨jr,classify square jm live jr⟩))
    exact .inr (.inr (.inr ⟨jt,classify cube jm live jt⟩))
  have realize : ∀ {n q}, SectionOrder Q e o K n →
      (∀ F', PowerSpace Q e o K n F' → TraceGain Q e o R' S' F' q) →
      SameRow Q j n → SameRow Q p q → LiveFamily Q o (JointMode Q e o K R' S' j p) := by
    rintro n q ⟨F',sf,⟨x,z,fx,nz⟩,law⟩ gain jn pq
    have pn : PowerSpace Q e o K n F' := ⟨sf,law⟩
    exact ⟨F',x,z,particle_joint_row w ⟨pn,gain _ pn⟩ jn pq,fx,nz⟩
  intro entry
  rcases entry with ⟨jo,pr⟩|⟨je,pe⟩|⟨jr,pg⟩|⟨jt,ph'⟩
  · exact realize ((particle_spectrum w kc two three).mpr (.inl am_refl)) zero jo pr
  · exact realize ((particle_spectrum w kc two three).mpr (.inr (.inl am_refl))) one je pe
  · exact realize ((particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))) square jr pg
  exact realize ((particle_spectrum w kc two three).mpr (.inr (.inr (.inr am_refl)))) cube jt ph'

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointWitnesses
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Six simultaneous examples including the independent zero test.
    This is a certificate to be constructed, never an input at return. -/
def JointWitnesses (Q : X → X → Prop) (e o r t g h : X) (K L : X → X → X → Prop)
    (R' S' : X → X → Prop) : Prop :=
  ∃ x H' F' B' A' D' U',
    let hit := fun j p J' => JointMode Q e o K R' S' j p J' ∧ J' x e ∧ ResolvedLine Q e o K L J'
    hit o r H' ∧ hit e e F' ∧ hit r r B' ∧ hit r g A' ∧ hit t h D' ∧ hit t e U' ∧
    (¬ FrameZeros Q e o H') ∧ (¬ FrameZeros Q e o F') ∧ FrameZeros Q e o B' ∧
    (¬ FrameZeros Q e o A') ∧ (¬ FrameZeros Q e o D') ∧ FrameZeros Q e o U'

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointSix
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Once the common witnesses have been produced, they give the
    reverse implication as well as a single locus of realization. -/
theorem particle_joint_six (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x)
    (grid : JointWitnesses Q e o r t g h K L R' S') :
    ∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
      (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
      (SameRow Q j r ∧ (SameRow Q p r ∨ SameRow Q p g)) ∨
      (SameRow Q j t ∧ (SameRow Q p h ∨ SameRow Q p e)) := by
  intro j p
  constructor
  · rintro ⟨F',x,z,jm,fx,live⟩
    exact particle_joint_only w kc lp two three neg opp ck dk back inv jm ⟨x,z,fx,live⟩
  obtain ⟨x,H',F',B',A',D',U',hh,hf,hb,ha,hd,hu,_⟩ := grid
  intro entry
  rcases entry with ⟨jo,pr⟩|⟨je,pe⟩|⟨jr,pr|pg⟩|⟨jt,ph|pe⟩
  · exact ⟨H',x,e,particle_joint_row w hh.1 jo pr,hh.2.1,am_one_live w⟩
  · exact ⟨F',x,e,particle_joint_row w hf.1 je pe,hf.2.1,am_one_live w⟩
  · exact ⟨B',x,e,particle_joint_row w hb.1 jr pr,hb.2.1,am_one_live w⟩
  · exact ⟨A',x,e,particle_joint_row w ha.1 jr pg,ha.2.1,am_one_live w⟩
  · exact ⟨D',x,e,particle_joint_row w hd.1 jt ph,hd.2.1,am_one_live w⟩
  exact ⟨U',x,e,particle_joint_row w hu.1 jt pe,hu.2.1,am_one_live w⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointPair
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The entire family of joint equations is independent of orientation. -/
theorem particle_joint_exchange (w : rw_marked Q e o f M D₀ P)
    (pair : (Equivalent R' U' ∧ Equivalent S' V') ∨ (Equivalent R' V' ∧ Equivalent S' U')) :
    ∀ F' j p, JointMode Q e o K R' S' j p F' ↔ JointMode Q e o K U' V' j p F' := by
  intro F' j p
  have same : ∀ {C' D' : X → X → Prop}, Equivalent R' C' → Equivalent S' D' →
      (TraceGain Q e o R' S' F' p ↔ TraceGain Q e o C' D' F' p) := by
    intro C' D' rc sd
    exact ⟨fun g x y z a b c d xy xz => g x y z a b c d ((rc x y).mpr xy) ((sd x z).mpr xz),
      fun g x y z a b c d xy xz => g x y z a b c d ((rc x y).mp xy) ((sd x z).mp xz)⟩
  have trace : TraceGain Q e o R' S' F' p ↔ TraceGain Q e o U' V' F' p := by
    rcases pair with ⟨ru,sv⟩|⟨rv,su⟩
    · exact same ru sv
    exact (same rv su).trans (particle_trace_reverse w)
  exact ⟨fun h => ⟨h.1,trace.mp h.2⟩,fun h => ⟨h.1,trace.mpr h.2⟩⟩


/-- For the same live centered section, the first motion has just
    two possible graphs. Its reciprocal fixes the second graph. Swapping
    those two graphs preserves every combined order and trace test. -/
theorem particle_joint_pair (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sh : SectionSpan Q e o (fun _ => True) K H') (zero : H' o o)
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) (keep : SectionMove R' H' H')
    (cu : TableAction K U') (dv : TableAction K V')
    (next : ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) (hold : SectionMove U' H' H') :
    ((Equivalent R' U' ∧ Equivalent S' V') ∨ (Equivalent R' V' ∧ Equivalent S' U')) ∧
    ∀ F' j p, JointMode Q e o K R' S' j p F' ↔ JointMode Q e o K U' V' j p F' := by
  obtain ⟨c,_,hc,_,_,_,_,_,_,vary⟩ := particle_factor_variable w kc lp two three four sh
  have co := particle_section_single w kc two three sh hc zero
  obtain ⟨x,z,hz,nz⟩ := live
  have test : SplitMotion Q K H' R' := ⟨ck,keep,S',dk,back⟩
  have other : SplitMotion Q K H' U' := ⟨cu,hold,V',dv,next⟩
  obtain ⟨A',B',_,_,_,inv,all⟩ :=
    (vary ⟨x,z,hz,fun zc => nz (am_trans zc co)⟩).2.2 ⟨R',test⟩
  have orient : ∀ {C' D' : X → X → Prop}, SplitMotion Q K H' C' →
      (∀ x y, C' x y ↔ D' y x) →
      (Equivalent C' A' ∧ Equivalent D' B') ∨ (Equivalent C' B' ∧ Equivalent D' A') := by
    intro C' D' split rev
    rcases all C' split with ca|cb
    · exact .inl ⟨ca,fun i j => (rev j i).symm.trans ((ca j i).trans (inv j i))⟩
    exact .inr ⟨cb,fun i j => (rev j i).symm.trans ((cb j i).trans (inv i j).symm)⟩
  have join : ∀ {C' D' E' : X → X → Prop}, Equivalent C' E' → Equivalent D' E' → Equivalent C' D' := by
    intro C' D' E' ce de i j
    exact (ce i j).trans (de i j).symm
  have pair : (Equivalent R' U' ∧ Equivalent S' V') ∨ (Equivalent R' V' ∧ Equivalent S' U') := by
    have first := orient test (particle_factor_inverse w kc lp ck dk back)
    have second := orient other (particle_factor_inverse w kc lp cu dv next)
    rcases first with ⟨ra,sb⟩|⟨rb,sa⟩
    · rcases second with ⟨ua,vb⟩|⟨ub,va⟩
      · exact .inl ⟨join ra ua,join sb vb⟩
      exact .inr ⟨join ra va,join sb ub⟩
    rcases second with ⟨ua,vb⟩|⟨ub,va⟩
    · exact .inr ⟨join rb vb,join sa ua⟩
    exact .inl ⟨join rb ub,join sa va⟩
  exact ⟨pair,particle_joint_exchange w pair⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointTransport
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Move the section and both motions by one shared comparison
    symmetry. The ray multiplier cancels from the fixed-section test.
    For arbitrary transported readings the trace equation is unchanged. -/
theorem particle_joint_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (sj : SectionSpan Q e o (fun _ => True) K J')
    (move : SharedRay Q e o K L H' J')
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (keep : SectionMove R' H' H') :
    ∃ T' U' V', TableAction K T' ∧ TableAction L T' ∧ TableAction K U' ∧ TableAction K V' ∧
      (∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) ∧ SectionMove U' J' J' ∧
      (∃ a, (¬ SameRow Q a o) ∧ ∀ x y u v, T' x y → H' x u → J' y v → am_mul Q e o a u v) ∧
      ∀ F' G', SectionMove T' F' G' → ∀ p,
        TraceGain Q e o R' S' F' p ↔ TraceGain Q e o U' V' G' p := by
  obtain ⟨T',a,kt,lt,live,read⟩ := move
  let U' := Chain (Chain (Reverse T') R') T'
  let V' := Chain (Chain (Reverse T') S') T'
  have inv := hs_action_reverse kt
  have pull : ∀ {W' : X → X → Prop} {x i j}, TableAction K W' → T' x i →
      Chain (Chain (Reverse T') W') T' i j → ∃ y, W' x y ∧ T' y j := by
    rintro W' x i j kw xi ⟨y,⟨p,pi,py⟩,yj⟩
    have px := (hs_action_linear w kc lp inv).2.1 (x:=i) (y:=p) (u:=x) pi xi
    exact ⟨y,kw.respects ((hs_point_rows w kc lp p x).2.mp px) am_refl py,yj⟩
  refine ⟨T',U',V',kt,lt,action_chain (action_chain inv ck) kt,
    action_chain (action_chain inv dk) kt,?_,?_,⟨a,live,read⟩,?_⟩
  · intro i j k ij ik
    obtain ⟨x,xi⟩ := kt.onto i
    obtain ⟨y,xy,yj⟩ := pull ck xi ij
    obtain ⟨z,xz,zk⟩ := pull dk xi ik
    exact (hs_action_linear w kc lp kt).2.2.1 yj zk xi (back x y z xy xz)
  · rintro i j ⟨y,⟨x,xi,xy⟩,yj⟩ b
    obtain ⟨u,hx⟩ := (particle_span w kc two three sh x).1
    have hy := (keep xy u).mp hx
    obtain ⟨p,ji⟩ := (particle_span w kc two three sj i).1
    obtain ⟨q,jj⟩ := (particle_span w kc two three sj j).1
    have pq := am_congr w (read x i u p xi hx ji) (read y j u q yj hy jj) am_refl am_refl
    have jp := particle_section_rows w kc sj jj (am_rev pq)
    exact ⟨fun ib => particle_section_rows w kc sj jp (particle_section_single w kc two three sj ji ib),
      fun jb => particle_section_rows w kc sj ji (particle_section_single w kc two three sj jp jb)⟩
  intro F' G' fg p
  constructor
  · intro hf i j k b c d s ij ik gi gj gk cd
    obtain ⟨x,xi⟩ := kt.onto i
    obtain ⟨y,xy,yj⟩ := pull ck xi ij
    obtain ⟨z,xz,zk⟩ := pull dk xi ik
    exact hf x y z b c d s xy xz ((fg xi b).mpr gi) ((fg yj c).mpr gj) ((fg zk d).mpr gk) cd
  intro hg x y z b c d s xy xz fx fy fz cd
  obtain ⟨i,xi⟩ := kt.total x
  obtain ⟨j,yj⟩ := kt.total y
  obtain ⟨k,zk⟩ := kt.total z
  exact hg i j k b c d s ⟨y,⟨x,xi,xy⟩,yj⟩ ⟨z,⟨x,xi,xz⟩,zk⟩
    ((fg xi b).mp fx) ((fg yj c).mp fy) ((fg zk d).mp fz) cd

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointCarry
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- All six sections use the same comparison symmetry and the same
    moved input. Each carries its scaling order, trace equation,
    resolved line and frame zero test along that symmetry. -/
theorem particle_joint_carry (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (kt : TableAction K T') (lt : TableAction L T')
    (matching : ∀ F' G', SectionMove T' F' G' → ∀ p,
      TraceGain Q e o R' S' F' p ↔ TraceGain Q e o U' V' G' p)
    (grid : JointWitnesses Q e o r t g h K L R' S') :
    JointWitnesses Q e o r t g h K L U' V' := by
  obtain ⟨x,_,_,_,_,_,_,hh,hf,hb,ha,hd,hu,nh,nf,zb,na,nd,zu⟩ := grid
  obtain ⟨y,xy⟩ := kt.total x
  have carry : ∀ {j p} {F' : X → X → Prop},
      (JointMode Q e o K R' S' j p F' ∧ F' x e ∧ ResolvedLine Q e o K L F') →
      ∃ G', (JointMode Q e o K U' V' j p G' ∧ G' y e ∧ ResolvedLine Q e o K L G') ∧
        (FrameZeros Q e o F' ↔ FrameZeros Q e o G') := by
    rintro j p F' ⟨⟨pf,gain⟩,fx,line⟩
    obtain ⟨G',sg,move⟩ := section_image (B:=fun _ => True) kt (fun _ => Iff.rfl) pf.1
    have pg := (particle_power_space w kc lp j).2.2.2 T' F' G' kt lt pf move
    have ray := particle_orbit_motion w kc two three sg kt lt move
    exact ⟨G',⟨⟨pg,(matching F' G' move p).mp gain⟩,(move xy e).mp fx,
      particle_orbit_preserve w kc lp two three four line sg ray⟩,
      particle_orbit_zeros w kc lp two three pf.1 sg ray⟩
  obtain ⟨H',ih,zh⟩ := carry hh
  obtain ⟨F',if',zf⟩ := carry hf
  obtain ⟨B',ib,bz⟩ := carry hb
  obtain ⟨A',ia,za⟩ := carry ha
  obtain ⟨D',id',zd⟩ := carry hd
  obtain ⟨W',iu,uz⟩ := carry hu
  exact ⟨y,H',F',B',A',D',W',ih,if',ib,ia,id',iu,
    fun z => nh (zh.mpr z),fun z => nf (zf.mpr z),bz.mp zb,
    fun z => na (za.mpr z),fun z => nd (zd.mpr z),uz.mp zu⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointReturnLine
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Pull an arbitrary joint reading back to the reference line.
    The nonzero transport multiplier divides its ratio to the reference,
    giving one ratio at all outputs of the common motion. -/
theorem particle_joint_return_line (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (sj : SectionSpan Q e o (fun _ => True) K J')
    (kt : TableAction K T') (lt : TableAction L T')
    (na : ¬ SameRow Q a o)
    (ratio : ∀ x y u v, T' x y → H' x u → J' y v → am_mul Q e o a u v)
    (matching : ∀ F' G', SectionMove T' F' G' → ∀ p,
      TraceGain Q e o R' S' F' p ↔ TraceGain Q e o U' V' G' p)
    (axis : ∀ I', JointMode Q e o K R' S' r r I' → ∃ p, SectionRatio Q e o H' I' p) :
    ∀ I', JointMode Q e o K U' V' r r I' → ∃ p, SectionRatio Q e o J' I' p := by
  intro I' mode
  obtain ⟨F',pf,pull⟩ := particle_space_pull (particle_power_space w kc lp r) kt lt mode.1
  have move : SectionMove T' F' I' := fun {x y} xy z => pull x y z xy
  obtain ⟨p,read⟩ := axis F' ⟨pf,(matching F' I' move r).mpr mode.2⟩
  obtain ⟨t,et⟩ := kt.total e
  obtain ⟨u,hu⟩ := (particle_span w kc two three sh e).1
  obtain ⟨v,jv⟩ := (particle_span w kc two three sj t).1
  obtain ⟨z,fz⟩ := (particle_span w kc two three pf.1 e).1
  obtain ⟨b,ba⟩ := ap_divide w (ad_axis w (ratio e t u v et hu jv)) (ad_axis w (read e u z hu fz)) na
  refine ⟨b,?_⟩
  intro y c d jy iy
  obtain ⟨x,xy⟩ := kt.onto y
  obtain ⟨i,hx⟩ := (particle_span w kc two three sh x).1
  exact particle_reassociate w ba (ratio x y i c xy hx jy) (read x i d hx ((move xy d).mpr iy))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointAxis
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- On either label the quadratic scales by the square of its phase.
    An invariant nonzero value would identify the two distinct phases.
    The two zeros therefore place every fixed quadratic on the same line. -/
theorem particle_joint_axis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ph : SixthPair Q e o a b) (_pair : PairResolution Q e o F' G')
    (first : ∀ x z, F' x z ↔ ap_value Q e o x e z)
    (second : ∀ x z, G' x z ↔ ap_value Q e o x f z)
    (ck : TableAction K R') (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (pb : PowerSpace Q e o K r B') (wb : AxisWeight Q e o K L e B')
    (live : ∃ x z, B' x z ∧ ¬ SameRow Q z o) :
    ∀ J', PowerSpace Q e o K r J' → SectionMove R' J' J' → ∃ p, SectionRatio Q e o B' J' p := by
  intro J' pj fixed
  have blank : ∀ u p q, SixthPair Q e o p q →
      (∀ y, R' u y → am_mul Q e o p u y) → J' u o := by
    intro u p q phases eigen
    obtain ⟨y,uy⟩ := ck.total u
    obtain ⟨z,uz⟩ := (particle_span w kc two three pj.1 u).1
    rcases ro_cases w z with zo|nz
    · exact particle_section_rows w kc pj.1 uz zo
    have axis := ad_axis w phases.2.2
    obtain ⟨c,pp,_⟩ := am_total w axis p
    have gain := particle_power_gain w pj.2 (rpow_succ (rpow_one w axis) two pp)
    obtain ⟨d,cz,yd⟩ := gain u y z (eigen y uy) uz
    have dz := particle_section_single w kc two three pj.1 yd ((fixed uy z).mp uz)
    have ce := particle_action_cancel w nz (am_move w cz am_refl am_refl dz) am_one_left
    have np : ¬ SameRow Q p o := fun h => am_one_live w ((am_zero w phases.2.2).mpr (.inl h))
    exact False.elim ((particle_factor_six w phases).2.2.2.1 ((am_cancel w np pp phases.2.2).mpr ce))
  have star := (particle_factor_six w ph).1
  have je := blank e a b ph (fun _ => particle_factor_eigen w kc lp first ck star ph.2.2 fr)
  have jf := blank f b a (sixth_reverse w ph) (fun _ =>
    particle_factor_eigen w kc lp second ck (am_star_rev w star) (am_reverse w ph.2.2) gr)
  have wj := particle_product_axis w kc lp two three four pj je jf
  have ord : SectionOrder Q e o K r := (particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  obtain ⟨p,ratio,_⟩ := particle_line_ratio w kc lp two three four ord pb pj live one wb wj
  exact ⟨p,ratio⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointFrame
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Keep both labels of the marked frame through multiplication.
    The same point gives unit readings on the two coordinates,
    the two quadratics and the two cubics. The mixed quadratic
    has a perpendicular frame of zeros and a resolved line. -/
theorem particle_joint_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∃ x F' G' A' B' D' U', PairResolution Q e o F' G' ∧
      (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧ (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      PowerSpace Q e o K e F' ∧ PowerSpace Q e o K e G' ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
      PowerSpace Q e o K t D' ∧ PowerSpace Q e o K t U' ∧ AxisWeight Q e o K L e B' ∧
      F' x e ∧ G' x e ∧ A' x e ∧ B' x e ∧ D' x e ∧ U' x e ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧
      B' o o ∧ FrameZeros Q e o B' ∧ ResolvedLine Q e o K L B' ∧
      ResolvedLine Q e o K L F' ∧ ResolvedLine Q e o K L A' ∧
      ResolvedLine Q e o K L D' ∧ ResolvedLine Q e o K L U' := by
  obtain ⟨x,F',G',pair,first,second,fx,gx,pf,wf,pg,wg⟩ := particle_line_basis w kc lp two three
  obtain ⟨A',B',_,D',U',_,_,sa,sb,_,sd,su,_,_,ff,fg,_,fa,fb,_⟩ :=
    particle_line_products w kc two three first second
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  obtain ⟨pa,wa⟩ := particle_line_add w kc two three pf pf sa ff wf wf two oo
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨pb,wb⟩ := particle_line_add w kc two three pf pg sb fg wf wg two oe
  have er := an_swap w three
  obtain ⟨pd,wd⟩ := particle_line_add w kc two three pf pa sd fa wf wa er oo
  obtain ⟨pu,wu⟩ := particle_line_add w kc two three pf pb su fb wf wb er oe
  have ax := particle_line_unit_product w kc two three sa ff fx fx
  have bx := particle_line_unit_product w kc two three sb fg fx gx
  have dx := particle_line_unit_product w kc two three sd fa fx ax
  have ux := particle_line_unit_product w kc two three su fb fx bx
  have bo := (particle_orbit_product_zero w kc two three pf.1 pg.1 sb fg o).mpr
    (.inl ((first o o).mpr (ap_zero w e)))
  have base := particle_primitive_basis w
  have swap := (particle_product_pair w kc lp base.2.2.1 base.2.1 second first).mpr
    (ap_swap w base.2.2.2 am_star_zero)
  obtain ⟨_,_,frame,_,line,_⟩ := particle_product_line w kc lp two three four
    ⟨G',pair⟩ ⟨F',swap⟩ pb fg
  exact ⟨x,F',G',A',B',D',U',pair,first,second,pf,pg,pa,pb,pd,pu,wb,fx,gx,ax,bx,dx,ux,
    ff,fg,fa,fb,bo,frame.mpr pair,line.mpr (.inr pair),
    particle_orbit_marked w kc lp pf ⟨x,e,fx,am_one_live w⟩ wf,
    particle_orbit_marked w kc lp pa ⟨x,e,ax,am_one_live w⟩ wa,
    particle_orbit_marked w kc lp pd ⟨x,e,dx,am_one_live w⟩ wd,
    particle_orbit_marked w kc lp pu ⟨x,e,ux,am_one_live w⟩ wu⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointPeak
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- At either doubled gain the signed three-point average recovers
    the original section. Its motion law therefore holds for the
    section itself. The reciprocal motion gives the converse. -/
theorem particle_joint_peak (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x) :
    (∀ F', SectionSpan Q e o (fun _ => True) K F' →
      (TraceGain Q e o R' S' F' r ↔ SectionMove R' F' F')) ∧
    (∀ F', SectionSpan Q e o (fun _ => True) K F' →
      (TraceGain Q e o R' S' F' h ↔ MotionGain Q e o R' F' g)) := by
  have peak : ∀ {F' : X → X → Prop} {d p : X},
      SectionSpan Q e o (fun _ => True) K F' → am_mul Q e o d d e → IntrinsicSum Q d d p →
      (TraceGain Q e o R' S' F' p → SectionGain Q e o F' g d) →
      (TraceGain Q e o R' S' F' p ↔ MotionGain Q e o R' F' d) := by
    intro F' d p sf sq twice parity
    constructor
    · intro hf
      refine (particle_trace_move w kc two three ck dk back inv neg sq sf (parity hf)
        (A':=F') ?_).1
      intro x y z a b c i xy xz fa fb fc fi
      have law := an_group w
      obtain ⟨u,da,_⟩ := am_total w (ad_axis w sq) a
      obtain ⟨v,bc⟩ := law.reversible.toProbeSum.total b c
      have pa := hf x y z a b c v xy xz fa fb fc bc
      have ru := (ri_double w two).mpr (ad_right w law twice da da pa)
      have rt := an_sum_axis w (ad_axis w ru) am_unit three
      obtain ⟨k,tu,_⟩ := am_total w rt u
      have uv := ad_right w law (an_swap w three) am_one_left ru tu
      have di := am_move w da am_refl (particle_section_single w kc two three sf fa fi) am_refl
      exact ⟨u,v,k,u,da,bc,uv,di,tu⟩
    intro motion
    exact particle_trace_gain_add w motion (particle_factor_reciprocal w inv sq motion) twice
  constructor
  · intro F' sf
    have even : TraceGain Q e o R' S' F' r → SectionGain Q e o F' g e := fun hf =>
      (particle_trace_sign w kc lp two three neg opp ck dk back inv sf hf).1 (.inl am_refl)
    refine (peak sf am_one_left two even).trans ?_
    constructor
    · intro motion x y xy z
      constructor
      · intro fx
        obtain ⟨b,fy⟩ := (particle_span w kc two three sf y).1
        exact particle_section_rows w kc sf fy
          (am_congr w (motion x y z b xy fx fy) am_one_left am_refl am_refl)
      intro fy
      obtain ⟨a,fx⟩ := (particle_span w kc two three sf x).1
      exact particle_section_rows w kc sf fx
        (am_congr w am_one_left (motion x y a z xy fx fy) am_refl am_refl)
    intro move x y a b xy fa fb
    exact am_move w am_one_left am_refl am_refl
      (particle_section_single w kc two three sf ((move xy a).mp fa) fb)
  intro F' sf
  exact peak sf (sign_unit w neg) (particle_trace_twice w neg two opp) (fun hf =>
    (particle_trace_sign w kc lp two three neg opp ck dk back inv sf hf).2 (.inl am_refl))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointReference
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- One pair of motions realizes all six joint responses at one point.
    Its fixed quadratics are confined to one scalar line. -/
theorem particle_joint_reference (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) :
    ∃ H' R' S', PowerSpace Q e o K r H' ∧ H' o o ∧ ResolvedLine Q e o K L H' ∧
      FrameZeros Q e o H' ∧ TableAction K R' ∧ TableAction K S' ∧
      (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧ SectionMove R' H' H' ∧
      JointWitnesses Q e o r t g h K L R' S' ∧
      (∀ J', JointMode Q e o K R' S' r r J' → ∃ p, SectionRatio Q e o H' J' p) := by
  obtain ⟨x,F',G',A',B',D',U',pair,first,second,pf,pg,pa,pb,pd,pu,wb,fx,gx,ax,bx,dx,ux,
    ff,fg,fa,fb,bo,frame,line,rf,ra,rd,ru⟩ := particle_joint_frame w kc lp two three four
  obtain ⟨R',S',test,dual,_,_,back,inv,_,fr,gr,fs,gs,_⟩ :=
    particle_factor_complete w kc lp two three pair pb.1 fg ph
  have fixed := (particle_joint_peak w kc lp two three neg opp test.1 dual.1 back inv).1
  refine ⟨B',R',S',pb,bo,line,frame,test.1,dual.1,back,test.2.1,?_,?_⟩
  · obtain ⟨H',hp,wh,all⟩ := particle_line_constant w kc lp two three
    obtain ⟨zero,one⟩ := particle_joint_low w kc lp two three test.1 dual.1 back
    obtain ⟨m,bm,aa,am⟩ := particle_trace_phase w ph neg
    have rev := sixth_reverse w ph
    obtain ⟨n,an',bb,bn⟩ := particle_trace_phase w rev neg
    obtain ⟨_,mn⟩ := (an_group w).reversible.toProbeSum.total m n
    have mg := (ag_rows w am_refl am_refl
      (an_unique w (raq_neg_add w bm an' rev.2.1 mn) neg)).mp mn
    have ar := particle_trace_gain_product w kc two three pf.1 pf.1 ff fr fr aa
    have az := particle_trace_gain_product w kc two three pf.1 pf.1 ff fs fs bb
    have br := particle_trace_gain_product w kc two three pf.1 pg.1 fg fr gr ph.2.2
    have bz := particle_trace_gain_product w kc two three pf.1 pg.1 fg fs gs rev.2.2
    have ta := particle_trace_gain_add w ar az mg
    have tb := particle_trace_gain_add w br bz two
    have td := particle_trace_gain_add w
      (particle_trace_gain_product w kc two three pf.1 pa.1 fa fr ar am)
      (particle_trace_gain_product w kc two three pf.1 pa.1 fa fs az bn)
      (particle_trace_twice w neg two opp)
    have tu := particle_trace_gain_add w
      (particle_trace_gain_product w kc two three pf.1 pb.1 fb fr br (am_one_right w rev.1))
      (particle_trace_gain_product w kc two three pf.1 pb.1 fb fs bz (am_one_right w ph.1)) ph.2.1
    have rh := particle_orbit_marked w kc lp hp ⟨x,e,all x,am_one_live w⟩ wh
    obtain ⟨zh,zf,za,zb,zd,zu⟩ := particle_orbit_patterns w kc lp two three hp.1 pf.1 pg.1
      pa.1 pb.1 pd.1 pu.1 pair all ff fg fa fb
    exact ⟨x,H',F',B',A',D',U',⟨⟨hp,zero _ hp⟩,all x,rh⟩,⟨⟨pf,one _ pf⟩,fx,rf⟩,
      ⟨⟨pb,tb⟩,bx,line⟩,⟨⟨pa,ta⟩,ax,ra⟩,⟨⟨pd,td⟩,dx,rd⟩,⟨⟨pu,tu⟩,ux,ru⟩,
      zh,zf,zb,za,zd,zu⟩
  intro J' jm
  exact particle_joint_axis w kc lp two three four ph pair first second test.1 fr gr
    pb wb line.2.1 J' jm.1 ((fixed J' jm.1.1).mp jm.2)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointAlign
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

theorem particle_joint_relabel
    (same : ∀ F' j p, JointMode Q e o K U' V' j p F' ↔ JointMode Q e o K R' S' j p F')
    (grid : JointWitnesses Q e o r t g h K L U' V') :
    JointWitnesses Q e o r t g h K L R' S' := by
  obtain ⟨x,H',F',B',A',D',G',ho,fe,br,ar,dt,gt,zeros⟩ := grid
  exact ⟨x,H',F',B',A',D',G',⟨(same _ _ _).mp ho.1,ho.2⟩,⟨(same _ _ _).mp fe.1,fe.2⟩,
    ⟨(same _ _ _).mp br.1,br.2⟩,⟨(same _ _ _).mp ar.1,ar.2⟩,
    ⟨(same _ _ _).mp dt.1,dt.2⟩,⟨(same _ _ _).mp gt.1,gt.2⟩,zeros⟩


/-- Any live centered section fixed by a complementary motion is in
    the same shared class as the reference. The transported pair and
    the given pair agree on all tests, including the full quadratic line. -/
theorem particle_joint_align (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (sh : SectionSpan Q e o (fun _ => True) K H') (zero : H' o o)
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) (keep : SectionMove R' H' H') :
    JointMode Q e o K R' S' r r H' ∧ JointWitnesses Q e o r t g h K L R' S' ∧
    ∀ J', JointMode Q e o K R' S' r r J' → ∃ p, SectionRatio Q e o H' J' p := by
  obtain ⟨a,b,six⟩ := sixth_pair w
  obtain ⟨B',A',C',pb,_,line,frame,ca,dc,sum,fixed,grid,axis⟩ :=
    particle_joint_reference w kc lp two three four neg opp six
  have test : ∃ Z', SplitMotion Q K H' Z' := ⟨R',ck,keep,S',dk,back⟩
  obtain ⟨_,order,thermal⟩ := particle_factor_agreement w kc lp two three four sh zero live
  obtain ⟨ph,zh⟩ := order.mp test
  obtain ⟨_,_,_,_,_,po,lo,wo,move⟩ := thermal.mp test
  have resolved := particle_orbit_preserve w kc lp two three four
    (particle_orbit_marked w kc lp po lo wo) sh move
  have bh := (particle_orbit_class w kc lp two three four line resolved).mpr
    ⟨⟨r,pb,ph⟩,fun _ => zh,fun _ => frame⟩
  obtain ⟨T',U',V',kt,lt,cu,dv,next,hold,⟨_,na,ratio⟩,matching⟩ :=
    particle_joint_transport w kc lp two three pb.1 sh bh ca dc sum fixed
  have same := (particle_joint_pair w kc lp two three four sh zero live
    cu dv next hold ck dk back keep).2
  have all := particle_joint_carry w kc lp two three four kt lt matching grid
  have unique := particle_joint_return_line w kc lp two three pb.1 sh kt lt na ratio matching axis
  have inv := particle_factor_inverse w kc lp ck dk back
  have peak := (particle_joint_peak w kc lp two three neg opp ck dk back inv).1
  exact ⟨⟨ph,(peak _ sh).mpr keep⟩,particle_joint_relabel same all,
    fun J' jm => unique J' ((same J' r r).mpr jm)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointCases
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Test the motions before selecting a reference state. The scalar
    branch has four joint labels. Preserving any varying reading is
    equivalent to attaining all six, with one common set of witnesses. -/
theorem particle_joint_cases (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) :
    ((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) ∨ LiveFamily Q o (JointMode Q e o K R' S' r r)) ∧
    ((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) ↔ ¬ LiveFamily Q o (JointMode Q e o K R' S' r r)) ∧
    ((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) → ∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
        (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
        (SameRow Q j r ∧ SameRow Q p g) ∨ (SameRow Q j t ∧ SameRow Q p h)) ∧
    (LiveFamily Q o (JointMode Q e o K R' S' r r) ↔ ∃ H' c, SectionSpan Q e o (fun _ => True) K H' ∧ H' o c ∧
       (∃ x z, H' x z ∧ ¬ SameRow Q z c) ∧ SectionMove R' H' H') ∧
    (LiveFamily Q o (JointMode Q e o K R' S' r r) ↔ JointWitnesses Q e o r t g h K L R' S') ∧
    (LiveFamily Q o (JointMode Q e o K R' S' r r) → ∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
        (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
        (SameRow Q j r ∧ (SameRow Q p r ∨ SameRow Q p g)) ∨
        (SameRow Q j t ∧ (SameRow Q p h ∨ SameRow Q p e))) := by
  have inv := particle_factor_inverse w kc lp ck dk back
  have fixed := (particle_joint_peak w kc lp two three neg opp ck dk back inv).1
  have scalar : (Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) →
      (¬ LiveFamily Q o (JointMode Q e o K R' S' r r)) ∧
      (∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
        (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
        (SameRow Q j r ∧ SameRow Q p g) ∨ (SameRow Q j t ∧ SameRow Q p h)) := by
    intro eq
    rcases eq with ra|rb
    · exact (particle_joint_four w kc lp two three neg opp ph ck dk back ra).2
    exact (particle_joint_four w kc lp two three neg opp (sixth_reverse w ph) ck dk back rb).2
  have alt := particle_joint_alternative w kc lp two three ph ck dk back
  have either : (Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) ∨ LiveFamily Q o (JointMode Q e o K R' S' r r) := by
    rcases alt with eq|⟨H',hp,_,⟨x,z,hx,nz⟩,keep⟩
    · exact .inl eq
    exact .inr ⟨H',x,z,⟨hp,(fixed _ hp.1).mpr keep⟩,hx,nz⟩
  have change : LiveFamily Q o (JointMode Q e o K R' S' r r) → ∃ H' c, SectionSpan Q e o (fun _ => True) K H' ∧ H' o c ∧
       (∃ x z, H' x z ∧ ¬ SameRow Q z c) ∧ SectionMove R' H' H' := by
    intro live
    rcases alt with eq|⟨H',hp,ho,found,keep⟩
    · exact False.elim ((scalar eq).1 live)
    exact ⟨H',o,hp.1,ho,found,keep⟩
  have build : (∃ H' c, SectionSpan Q e o (fun _ => True) K H' ∧ H' o c ∧
       (∃ x z, H' x z ∧ ¬ SameRow Q z c) ∧ SectionMove R' H' H') → JointWitnesses Q e o r t g h K L R' S' := by
    rintro ⟨H',c,sh,hc,⟨x,z,hx,nz⟩,keep⟩
    obtain ⟨d,J',hd,sj,jo,_,same,vary,_⟩ := particle_factor_variable w kc lp two three four sh
    have dc := particle_section_single w kc two three sh hd hc
    have lj := vary.mp ⟨x,z,hx,fun zd => nz (am_trans zd dc)⟩
    have kj : SectionMove R' J' J' := ((same R').mp ⟨ck,keep,S',dk,back⟩).2.1
    exact (particle_joint_align w kc lp two three four neg opp sj jo lj ck dk back kj).2.1
  have live : JointWitnesses Q e o r t g h K L R' S' → LiveFamily Q o (JointMode Q e o K R' S' r r) := by
    intro grid
    exact (particle_joint_six w kc lp two three neg opp ck dk back inv grid r r).mpr
      (.inr (.inr (.inl ⟨am_refl,.inl am_refl⟩)))
  refine ⟨either,⟨fun eq => (scalar eq).1,?_⟩,fun eq => (scalar eq).2,
    ⟨change,fun varying => live (build varying)⟩,⟨fun hit => build (change hit),live⟩,
    fun hit => particle_joint_six w kc lp two three neg opp ck dk back inv (build (change hit))⟩
  intro no
  exact either.elim (fun eq => eq) (fun hit => False.elim (no hit))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointRecover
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The subspace of fixed quadratics alone determines the two motions
    up to exchange. Even if both actions are scalar there is only the
    one unordered pair of phases. -/
theorem particle_joint_recover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (cu : TableAction K U') (dv : TableAction K V')
    (next : ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) :
    ((∀ F', JointMode Q e o K R' S' r r F' ↔ JointMode Q e o K U' V' r r F') ↔
      (Equivalent R' U' ∧ Equivalent S' V') ∨ (Equivalent R' V' ∧ Equivalent S' U')) ∧
    ((∀ F', JointMode Q e o K R' S' r r F' ↔ JointMode Q e o K U' V' r r F') ↔
      ∀ F' j p, JointMode Q e o K R' S' j p F' ↔ JointMode Q e o K U' V' j p F') := by
  have here := (particle_joint_peak w kc lp two three neg opp ck dk back
    (particle_factor_inverse w kc lp ck dk back)).1
  have there := (particle_joint_peak w kc lp two three neg opp cu dv next
    (particle_factor_inverse w kc lp cu dv next)).1
  have force : (∀ F', JointMode Q e o K R' S' r r F' ↔ JointMode Q e o K U' V' r r F') →
      (Equivalent R' U' ∧ Equivalent S' V') ∨ (Equivalent R' V' ∧ Equivalent S' U') := by
    intro same
    rcases particle_joint_alternative w kc lp two three ph ck dk back with
        scalar|⟨H',hp,ho,live,fixed⟩
    · rcases particle_joint_alternative w kc lp two three ph cu dv next with
          other|⟨H',hp,ho,live,fixed⟩
      · have join : ∀ {X' Y' Z' : X → X → Prop}, Equivalent X' Z' → Equivalent Y' Z' →
            Equivalent X' Y' := fun {X' Y' Z'} xz yz i j => (xz i j).trans (yz i j).symm
        have rev := sixth_reverse w ph
        rcases scalar with ra|rb
        · have sb := (particle_joint_scalar w kc lp two three neg opp ph ck dk back ra).1
          rcases other with ua|ub
          · have vb := (particle_joint_scalar w kc lp two three neg opp ph cu dv next ua).1
            exact .inl ⟨join ra ua,join sb vb⟩
          have va := (particle_joint_scalar w kc lp two three neg opp rev cu dv next ub).1
          exact .inr ⟨join ra va,join sb ub⟩
        have sa := (particle_joint_scalar w kc lp two three neg opp rev ck dk back rb).1
        rcases other with ua|ub
        · have vb := (particle_joint_scalar w kc lp two three neg opp ph cu dv next ua).1
          exact .inr ⟨join rb vb,join sa ua⟩
        have va := (particle_joint_scalar w kc lp two three neg opp rev cu dv next ub).1
        exact .inl ⟨join rb ub,join sa va⟩
      have first : SectionMove R' H' H' := (here H' hp.1).mp ((same H').mpr ⟨hp,(there H' hp.1).mpr fixed⟩).2
      exact (particle_joint_pair w kc lp two three four hp.1 ho live
        ck dk back first cu dv next fixed).1
    have second : SectionMove U' H' H' := (there H' hp.1).mp ((same H').mp ⟨hp,(here H' hp.1).mpr fixed⟩).2
    exact (particle_joint_pair w kc lp two three four hp.1 ho live
      ck dk back fixed cu dv next second).1
  exact ⟨⟨force,fun pair F' => particle_joint_exchange w pair F' r r⟩,
    ⟨fun same => particle_joint_exchange w (force same),fun all F' => all F' r r⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointLine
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The whole fixed quadratic space is a single scalar line. Zero
    belongs as well, and every multiplier is determined by one live value. -/
theorem particle_joint_line (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (sh : SectionSpan Q e o (fun _ => True) K H') (zero : H' o o)
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) (keep : SectionMove R' H' H') :
    JointMode Q e o K R' S' r r H' ∧ JointWitnesses Q e o r t g h K L R' S' ∧
    ∀ J', SectionSpan Q e o (fun _ => True) K J' →
      (JointMode Q e o K R' S' r r J' ↔ ∃ p, SectionRatio Q e o H' J' p) ∧
      ∀ a b, SectionRatio Q e o H' J' a → SectionRatio Q e o H' J' b → SameRow Q a b := by
  obtain ⟨base,grid,axis⟩ := particle_joint_align w kc lp two three four neg opp sh zero live ck dk back keep
  obtain ⟨x,u,hx,nz⟩ := live
  refine ⟨base,grid,?_⟩
  intro J' sj
  obtain ⟨v,jx⟩ := (particle_span w kc two three sj x).1
  refine ⟨⟨axis J',?_⟩,fun _ _ first second =>
    particle_action_cancel w nz (first x u v hx jx) (second x u v hx jx)⟩
  rintro ⟨p,ratio⟩
  have scaled := (particle_power_space w kc lp r).2.1.1 p H'
    (ad_axis w (ratio x u v hx jx)) base.1
  have eq : Equivalent (SectionScale Q e o p H') J' := by
    intro y z
    constructor
    · rintro ⟨a,ha,pa⟩
      obtain ⟨b,jb⟩ := (particle_span w kc two three sj y).1
      exact particle_section_rows w kc sj jb
        (am_congr w (ratio y a b ha jb) pa am_refl am_refl)
    intro jz
    obtain ⟨a,ha⟩ := (particle_span w kc two three sh y).1
    exact ⟨a,ha,ratio y a z ha jz⟩
  have inv := particle_factor_inverse w kc lp ck dk back
  refine ⟨(particle_power_space w kc lp r).2.2.1 _ _ scaled eq,
    ((particle_joint_peak w kc lp two three neg opp ck dk back inv).1 _ sj).mpr ?_⟩
  intro y z yz i
  constructor
  · intro jy
    obtain ⟨a,ha,pa⟩ := (eq y i).mpr jy
    exact (eq z i).mp ⟨a,(keep yz a).mp ha,pa⟩
  intro jz
  obtain ⟨a,ha,pa⟩ := (eq z i).mpr jz
  exact (eq y i).mp ⟨a,(keep yz a).mpr ha,pa⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointAll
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The inventory, decomposition and reconstruction apply to a
    complementary pair before choosing any reference reading. -/
theorem particle_joint_all (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) :
    (((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) ∨ LiveFamily Q o (JointMode Q e o K R' S' r r)) ∧
      ((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) ↔ ¬ LiveFamily Q o (JointMode Q e o K R' S' r r)) ∧
      ((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) → ∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
          (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
          (SameRow Q j r ∧ SameRow Q p g) ∨ (SameRow Q j t ∧ SameRow Q p h)) ∧
      (LiveFamily Q o (JointMode Q e o K R' S' r r) ↔ ∃ H' c, SectionSpan Q e o (fun _ => True) K H' ∧ H' o c ∧
         (∃ x z, H' x z ∧ ¬ SameRow Q z c) ∧ SectionMove R' H' H') ∧
      (LiveFamily Q o (JointMode Q e o K R' S' r r) ↔ JointWitnesses Q e o r t g h K L R' S') ∧
      (LiveFamily Q o (JointMode Q e o K R' S' r r) → ∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
          (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
          (SameRow Q j r ∧ (SameRow Q p r ∨ SameRow Q p g)) ∨
          (SameRow Q j t ∧ (SameRow Q p h ∨ SameRow Q p e)))) ∧
    (∀ F', SectionSpan Q e o (fun _ => True) K F' →
        ∃ A' B' C' D' U' V', JointParts Q e o r t g h K R' S' F' A' B' C' D' U' V' ∧
          ∀ G' H' I' J' W' Z', JointParts Q e o r t g h K R' S' F' G' H' I' J' W' Z' →
            Equivalent A' G' ∧ Equivalent B' H' ∧ Equivalent C' I' ∧ Equivalent D' J' ∧
            Equivalent U' W' ∧ Equivalent V' Z') ∧
    (∀ U' V', TableAction K U' → TableAction K V' →
      (∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) →
      ((∀ F', JointMode Q e o K R' S' r r F' ↔ JointMode Q e o K U' V' r r F') ↔
        (Equivalent R' U' ∧ Equivalent S' V') ∨ (Equivalent R' V' ∧ Equivalent S' U')) ∧
      ((∀ F', JointMode Q e o K R' S' r r F' ↔ JointMode Q e o K U' V' r r F') ↔
        ∀ F' j p, JointMode Q e o K R' S' j p F' ↔ JointMode Q e o K U' V' j p F')) ∧
    (∀ H', SectionSpan Q e o (fun _ => True) K H' → H' o o →
      (∃ x z, H' x z ∧ ¬ SameRow Q z o) → SectionMove R' H' H' →
      JointMode Q e o K R' S' r r H' ∧ JointWitnesses Q e o r t g h K L R' S' ∧
      ∀ J', SectionSpan Q e o (fun _ => True) K J' →
        (JointMode Q e o K R' S' r r J' ↔ ∃ p, SectionRatio Q e o H' J' p) ∧
        ∀ a b, SectionRatio Q e o H' J' a → SectionRatio Q e o H' J' b → SameRow Q a b) ∧
    (∀ F', SectionSpan Q e o (fun _ => True) K F' →
      (TraceGain Q e o R' S' F' r ↔ SectionMove R' F' F')) ∧
    ∀ F', SectionSpan Q e o (fun _ => True) K F' →
      (TraceGain Q e o R' S' F' h ↔ MotionGain Q e o R' F' g) := by
  have inv := particle_factor_inverse w kc lp ck dk back
  refine ⟨particle_joint_cases w kc lp two three four neg opp ph ck dk back,
    particle_joint_decompose w kc lp two three neg opp ck dk back inv,
    (fun _ _ cu dv next => particle_joint_recover w kc lp two three four neg opp ph
      ck dk back cu dv next),?_,particle_joint_peak w kc lp two three neg opp ck dk back inv⟩
  intro H' sh zero live keep
  exact particle_joint_line w kc lp two three four neg opp sh zero live ck dk back keep

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointCover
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Match each simultaneous witness to the earlier orbit classification
    by its order and the existence of a perpendicular pair of zeros.
    The same six witnesses are separated and cover every resolved line. -/
theorem particle_joint_distinct (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (grid : JointWitnesses Q e o r t g h K L R' S') :
    ∃ x H' F' B' A' D' U',
      let hit := fun j p J' => JointMode Q e o K R' S' j p J' ∧ J' x e ∧ ResolvedLine Q e o K L J'
      hit o r H' ∧ hit e e F' ∧ hit r r B' ∧ hit r g A' ∧ hit t h D' ∧ hit t e U' ∧
      (¬ FrameZeros Q e o H') ∧ (¬ FrameZeros Q e o F') ∧ FrameZeros Q e o B' ∧
      (¬ FrameZeros Q e o A') ∧ (¬ FrameZeros Q e o D') ∧ FrameZeros Q e o U' ∧
      (¬ SharedRay Q e o K L H' F') ∧ (¬ SharedRay Q e o K L H' B') ∧
      (¬ SharedRay Q e o K L H' A') ∧ (¬ SharedRay Q e o K L H' D') ∧
      (¬ SharedRay Q e o K L H' U') ∧ (¬ SharedRay Q e o K L F' B') ∧
      (¬ SharedRay Q e o K L F' A') ∧ (¬ SharedRay Q e o K L F' D') ∧
      (¬ SharedRay Q e o K L F' U') ∧ (¬ SharedRay Q e o K L B' A') ∧
      (¬ SharedRay Q e o K L B' D') ∧ (¬ SharedRay Q e o K L B' U') ∧
      (¬ SharedRay Q e o K L A' D') ∧ (¬ SharedRay Q e o K L A' U') ∧
      (¬ SharedRay Q e o K L D' U') ∧
      ∀ J', ResolvedLine Q e o K L J' →
        SharedRay Q e o K L H' J' ∨ SharedRay Q e o K L F' J' ∨
        SharedRay Q e o K L B' J' ∨ SharedRay Q e o K L A' J' ∨
        SharedRay Q e o K L D' J' ∨ SharedRay Q e o K L U' J' := by
  obtain ⟨x,H',F',B',A',D',U',hh,hf,hb,ha,hd,hu,nh,nf,zb,na,nd,zu⟩ := grid
  obtain ⟨H₀,F₀,A₀,B₀,D₀',U₀,oh,of',oa,ob,od,ou,
    nHF,nHA,nHB,nHD,nHU,nFA,nFB,nFD,nFU,nAB,nAD,nAU,nBD,nBU,nDU,cover⟩ :=
    particle_orbit_distinct w kc lp two three four
  let link := fun I' J' => SectionSpan Q e o (fun _ => True) K I' ∧
    SectionSpan Q e o (fun _ => True) K J' ∧ SharedRay Q e o K L I' J'
  have align : ∀ {I' J' j}, ResolvedLine Q e o K L I' → PowerSpace Q e o K j I' →
      ResolvedLine Q e o K L J' → PowerSpace Q e o K j J' →
      (FrameZeros Q e o I' ↔ FrameZeros Q e o J') → link I' J' :=
    fun {_ _ j} i pi j' pj same =>
      ⟨pi.1,pj.1,(particle_orbit_class w kc lp two three four i j').mpr ⟨⟨j,pi,pj⟩,same⟩⟩
  have blank : ∀ {I' J'}, (¬ FrameZeros Q e o I') → (¬ FrameZeros Q e o J') →
      (FrameZeros Q e o I' ↔ FrameZeros Q e o J') :=
    fun {_ _} ni nj => ⟨fun z => (ni z).elim,fun z => (nj z).elim⟩
  have lh := align hh.2.2 hh.1.1 oh.1 oh.2.1 (blank nh oh.2.2)
  have lf := align hf.2.2 hf.1.1 of'.1 of'.2.1 (blank nf of'.2.2)
  have lb := align hb.2.2 hb.1.1 ob.1 ob.2.1 ⟨fun _ => ob.2.2,fun _ => zb⟩
  have la := align ha.2.2 ha.1.1 oa.1 oa.2.1 (blank na oa.2.2)
  have ld := align hd.2.2 hd.1.1 od.1 od.2.1 (blank nd od.2.2)
  have lu := align hu.2.2 hu.1.1 ou.1 ou.2.1 ⟨fun _ => ou.2.2,fun _ => zu⟩
  have apart : ∀ {I' J' V' W'}, link I' V' → link J' W' →
      (¬ SharedRay Q e o K L V' W') → ¬ SharedRay Q e o K L I' J' := by
    intro I' J' V' W' iv jw no ij
    have vi := particle_orbit_symm w kc two three iv.1 iv.2.1 iv.2.2
    have vj := particle_orbit_trans w kc two three iv.2.1 iv.1 jw.1 vi ij
    exact no (particle_orbit_trans w kc two three iv.2.1 jw.1 jw.2.1 vj jw.2.2)
  have nBA : ¬ SharedRay Q e o K L B₀ A₀ :=
    fun ba => nAB (particle_orbit_symm w kc two three ob.1.1 oa.1.1 ba)
  refine ⟨x,H',F',B',A',D',U',hh,hf,hb,ha,hd,hu,nh,nf,zb,na,nd,zu,
    apart lh lf nHF,apart lh lb nHB,apart lh la nHA,apart lh ld nHD,apart lh lu nHU,
    apart lf lb nFB,apart lf la nFA,apart lf ld nFD,apart lf lu nFU,
    apart lb la nBA,apart lb ld nBD,apart lb lu nBU,
    apart la ld nAD,apart la lu nAU,apart ld lu nDU,?_⟩
  intro J' resolved
  obtain ⟨j,_,pj,_⟩ := particle_orbit_order w kc lp two three four resolved
  have via : ∀ {I' V'}, link I' V' → SharedRay Q e o K L V' J' → SharedRay Q e o K L I' J' :=
    fun {_ _} iv => particle_orbit_trans w kc two three iv.1 iv.2.1 resolved.1 iv.2.2
  rcases cover J' j resolved pj with ⟨_,m⟩|⟨_,m⟩|⟨_,m|m⟩|⟨_,m|m⟩
  · exact .inl (via lh m)
  · exact .inr (.inl (via lf m))
  · exact .inr (.inr (.inr (.inl (via la m))))
  · exact .inr (.inr (.inl (via lb m)))
  · exact .inr (.inr (.inr (.inr (.inl (via ld m)))))
  exact .inr (.inr (.inr (.inr (.inr (via lu m)))))


/-- Every resolved line has a representative with both a scaling
    order and a two-motion trace gain for these same motions. -/
theorem particle_joint_cover (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (grid : JointWitnesses Q e o r t g h K L R' S') :
    ∀ J', ResolvedLine Q e o K L J' → ∃ F' j p, JointMode Q e o K R' S' j p F' ∧
      ResolvedLine Q e o K L F' ∧ SharedRay Q e o K L F' J' := by
  obtain ⟨_,H',F',B',A',D',U',hh,hf,hb,ha,hd,hu,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cover⟩ := particle_joint_distinct w kc lp two three four grid
  intro J' resolved
  rcases cover J' resolved with m|m|m|m|m|m
  · exact ⟨H',o,r,hh.1,hh.2.2,m⟩
  · exact ⟨F',e,e,hf.1,hf.2.2,m⟩
  · exact ⟨B',r,r,hb.1,hb.2.2,m⟩
  · exact ⟨A',r,g,ha.1,ha.2.2,m⟩
  · exact ⟨D',t,h,hd.1,hd.2.2,m⟩
  exact ⟨U',t,e,hu.1,hu.2.2,m⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointCensus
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The live reading places the joint mode in one minimal invariant
    family. Its order alone fixes both thermal counts, even if a different
    live member of the family supplies the probe. -/
theorem particle_joint_census (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (jm : JointMode Q e o K R' S' j p F')
    (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o) :
    SharedAtom Q e o K L (PowerSpace Q e o K j) ∧
      (∀ 𝒮, SharedAtom Q e o K L 𝒮 → 𝒮 F' → ∀ G', 𝒮 G' ↔ PowerSpace Q e o K j G') ∧
      ∃ m c, IntrinsicSum Q j e m ∧ am_mul Q e o m m c ∧
        (∀ a b, SectorCensus Q e o (PowerSpace Q e o K j) a b ↔
          SameRow Q a m ∧ SameRow Q b c) ∧
        ∀ a b, ProjectionCensus Q e o j a b ↔ SameRow Q a m ∧ SameRow Q b c := by
  have order : SectionOrder Q e o K j := ⟨F',jm.1.1,live,jm.1.2⟩
  have cj := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨m,next⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨c,mm,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ cj next))) m
  obtain ⟨x,z,fx,nz⟩ := live
  refine ⟨(particle_atoms w kc lp two three four).mpr ⟨j,order,fun _ => Iff.rfl⟩,
    ?_,m,c,next,mm,?_,fun _ _ => thermal_census_shape w cj (an_swap w next) mm⟩
  · intro 𝒮 atom mem G'
    obtain ⟨n,ord,eq⟩ := (particle_atoms w kc lp two three four).mp atom
    have nj := particle_order_separate w kc two three ((eq _).mp mem) jm.1 fx nz
    exact (eq G').trans ((particle_sector_equal w kc two three ord).mpr nj G')
  intro a b
  constructor
  · rintro ⟨G',y,v,n,pg,gy,nv,power,census⟩
    have jn := particle_order_separate w kc two three pg ⟨pg.1,power⟩ gy nv
    have nm := (ag_rows w jn am_refl am_refl).mp next
    exact (thermal_census_shape w (count_move w cj jn) (an_swap w nm) mm).mp census
  intro rows
  exact ⟨F',x,z,j,jm.1,fx,nz,jm.1.2,(thermal_census_shape w cj (an_swap w next) mm).mpr rows⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointCritical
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Test a conjugate unit pair by the entire plane, one live linear
    reading, and the null comparison on the two tables. The three
    observations select the same phases before the case split. -/
theorem particle_joint_critical (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (star : am_star Q e o a b) (ab : am_mul Q e o a b e) :
    (SixthPair Q e o a b ↔ Critical Q e o a) ∧
    (SixthPair Q e o a b ↔
      TableAction K (am_mul Q e o a) ∧ TableAction K (am_mul Q e o b) ∧
      ∀ x y z, am_mul Q e o a x y → am_mul Q e o b x z → IntrinsicSum Q y z x) ∧
    (SixthPair Q e o a b ↔
      ∃ R' S' F', TableAction K R' ∧ TableAction K S' ∧
        (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
        PowerSpace Q e o K e F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧ MotionGain Q e o R' F' a) ∧
    ∃ c d, IntrinsicSum Q a c e ∧ IntrinsicSum Q c d a ∧
      (SixthPair Q e o a b ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
        (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R) := by
  have ra := ad_axis w ab
  have rb := ad_axis w (am_reverse w ab)
  have phase : SixthPair Q e o a b ↔ Critical Q e o a := by
    constructor
    · exact fun ph => ⟨b,star,ph.2.1⟩
    rintro ⟨u,au,sum⟩
    exact ⟨rb,(ag_rows w am_refl (am_star_congr w au star am_refl) am_refl).mp sum,ab⟩
  obtain ⟨c,ac⟩ := (an_group w).reversible.onto a e
  obtain ⟨d,cd⟩ := (an_group w).reversible.onto c a
  refine ⟨phase,⟨particle_joint_scalar_actions w kc lp,?_⟩,⟨?_,?_⟩,c,d,ac,cd,phase.trans ?_⟩
  · rintro ⟨_,_,sum⟩
    exact ⟨rb,sum e a b (am_one_right w ra) (am_one_right w rb),ab⟩
  · intro ph
    obtain ⟨ca,cb,back⟩ := particle_joint_scalar_actions w kc lp ph
    obtain ⟨F',sf,live,power⟩ := (particle_spectrum w kc two three (j:=e)).mpr (.inr (.inl am_refl))
    have pf : PowerSpace Q e o K e F' := ⟨sf,power⟩
    exact ⟨_,_,F',ca,cb,back,pf,live,particle_joint_scalar_linear w kc two three ph pf⟩
  · rintro ⟨R',S',F',ck,dk,back,pf,live,gain⟩
    have dual := particle_factor_reciprocal w (particle_factor_inverse w kc lp ck dk back) ab gain
    obtain ⟨p,sum⟩ := (an_group w).reversible.toProbeSum.total a b
    have jp : JointMode Q e o K R' S' e p F' := ⟨pf,particle_trace_gain_add w gain dual sum⟩
    have je : JointMode Q e o K R' S' e e F' :=
      ⟨pf,(particle_joint_low w kc lp two three ck dk back).2 F' pf⟩
    have pe := (particle_joint_indices w kc two three ck dk jp je live).2
    exact ⟨rb,(ag_rows w am_refl am_refl pe).mp sum,ab⟩
  constructor
  · intro line
    obtain ⟨I,F,l,index,_,graph⟩ := graph_line_witness w kc lp ra ac cd line
    exact ⟨X,I,F,_,index,graph⟩
  rintro ⟨_,_,_,_,index,graph⟩
  exact graph_null_line w kc lp ra ac cd index graph

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleJointReturn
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
variable {A' B' C' D' U' V' W' : X → X → Prop}
variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Both branches are realized at every unit. Every complementary
    pair is classified, including the case with no fixed variable state. -/
theorem particle_joint_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r t g h,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e t ∧
      IntrinsicSum Q e g o ∧ IntrinsicSum Q r h o ∧
      ((¬ SameRow Q r g) ∧ (¬ SameRow Q h e) ∧ (¬ SameRow Q r h) ∧
        (¬ SameRow Q r e) ∧ (¬ SameRow Q g h) ∧ (¬ SameRow Q g e)) ∧
      (∀ R' S' F' j p, JointMode Q e o K R' S' j p F' → (∃ x z, F' x z ∧ ¬ SameRow Q z o) →
        SharedAtom Q e o K L (PowerSpace Q e o K j) ∧
          (∀ 𝒮, SharedAtom Q e o K L 𝒮 → 𝒮 F' → ∀ G', 𝒮 G' ↔ PowerSpace Q e o K j G') ∧
          ∃ m c, IntrinsicSum Q j e m ∧ am_mul Q e o m m c ∧
            (∀ a b, SectorCensus Q e o (PowerSpace Q e o K j) a b ↔
              SameRow Q a m ∧ SameRow Q b c) ∧
            ∀ a b, ProjectionCensus Q e o j a b ↔ SameRow Q a m ∧ SameRow Q b c) ∧
      (∀ R' S', JointWitnesses Q e o r t g h K L R' S' →
        (∃ x H' F' B' A' D' U',
          let hit := fun j p J' => JointMode Q e o K R' S' j p J' ∧ J' x e ∧ ResolvedLine Q e o K L J'
          hit o r H' ∧ hit e e F' ∧ hit r r B' ∧ hit r g A' ∧ hit t h D' ∧ hit t e U' ∧
          (¬ FrameZeros Q e o H') ∧ (¬ FrameZeros Q e o F') ∧ FrameZeros Q e o B' ∧
          (¬ FrameZeros Q e o A') ∧ (¬ FrameZeros Q e o D') ∧ FrameZeros Q e o U' ∧
          (¬ SharedRay Q e o K L H' F') ∧ (¬ SharedRay Q e o K L H' B') ∧
          (¬ SharedRay Q e o K L H' A') ∧ (¬ SharedRay Q e o K L H' D') ∧
          (¬ SharedRay Q e o K L H' U') ∧ (¬ SharedRay Q e o K L F' B') ∧
          (¬ SharedRay Q e o K L F' A') ∧ (¬ SharedRay Q e o K L F' D') ∧
          (¬ SharedRay Q e o K L F' U') ∧ (¬ SharedRay Q e o K L B' A') ∧
          (¬ SharedRay Q e o K L B' D') ∧ (¬ SharedRay Q e o K L B' U') ∧
          (¬ SharedRay Q e o K L A' D') ∧ (¬ SharedRay Q e o K L A' U') ∧
          (¬ SharedRay Q e o K L D' U') ∧
          ∀ J', ResolvedLine Q e o K L J' →
            SharedRay Q e o K L H' J' ∨ SharedRay Q e o K L F' J' ∨
            SharedRay Q e o K L B' J' ∨ SharedRay Q e o K L A' J' ∨
            SharedRay Q e o K L D' J' ∨ SharedRay Q e o K L U' J') ∧
        (∀ J', ResolvedLine Q e o K L J' → ∃ F' j p, JointMode Q e o K R' S' j p F' ∧
          ResolvedLine Q e o K L F' ∧ SharedRay Q e o K L F' J')) ∧
      (∀ a b, am_star Q e o a b → am_mul Q e o a b e →
        (SixthPair Q e o a b ↔ Critical Q e o a) ∧
        (SixthPair Q e o a b ↔
          TableAction K (am_mul Q e o a) ∧ TableAction K (am_mul Q e o b) ∧
          ∀ x y z, am_mul Q e o a x y → am_mul Q e o b x z → IntrinsicSum Q y z x) ∧
        (SixthPair Q e o a b ↔
          ∃ R' S' F', TableAction K R' ∧ TableAction K S' ∧
            (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧
            PowerSpace Q e o K e F' ∧ (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧ MotionGain Q e o R' F' a) ∧
        ∃ c d, IntrinsicSum Q a c e ∧ IntrinsicSum Q c d a ∧
          (SixthPair Q e o a b ↔ ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L d I F R)) ∧
      (∃ a b, SixthPair Q e o a b) ∧
      ∀ a b, SixthPair Q e o a b →
        am_star Q e o a b ∧ Critical Q e o a ∧ Critical Q e o b ∧ (¬ SameRow Q a b) ∧
        (∀ c d, SixthPair Q e o c d →
          (SameRow Q c a ∧ SameRow Q d b) ∨ (SameRow Q c b ∧ SameRow Q d a)) ∧
        (∃ d, IntrinsicSum Q b d a ∧ NormAt Q e o d t) ∧
        (TableAction K (am_mul Q e o a) ∧ TableAction K (am_mul Q e o b) ∧
          ∀ x y z, am_mul Q e o a x y → am_mul Q e o b x z → IntrinsicSum Q y z x) ∧
        (∃ H' R' S', PowerSpace Q e o K r H' ∧ H' o o ∧ ResolvedLine Q e o K L H' ∧
          FrameZeros Q e o H' ∧ TableAction K R' ∧ TableAction K S' ∧
          (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) ∧ SectionMove R' H' H' ∧
          JointWitnesses Q e o r t g h K L R' S' ∧
          (∀ J', JointMode Q e o K R' S' r r J' → ∃ p, SectionRatio Q e o H' J' p)) ∧
        ∀ R' S', TableAction K R' → TableAction K S' →
          (∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) →
          (((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) ∨ LiveFamily Q o (JointMode Q e o K R' S' r r)) ∧
            ((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) ↔ ¬ LiveFamily Q o (JointMode Q e o K R' S' r r)) ∧
            ((Equivalent R' (am_mul Q e o a) ∨ Equivalent R' (am_mul Q e o b)) → ∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
                (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
                (SameRow Q j r ∧ SameRow Q p g) ∨ (SameRow Q j t ∧ SameRow Q p h)) ∧
            (LiveFamily Q o (JointMode Q e o K R' S' r r) ↔ ∃ H' c, SectionSpan Q e o (fun _ => True) K H' ∧ H' o c ∧
               (∃ x z, H' x z ∧ ¬ SameRow Q z c) ∧ SectionMove R' H' H') ∧
            (LiveFamily Q o (JointMode Q e o K R' S' r r) ↔ JointWitnesses Q e o r t g h K L R' S') ∧
            (LiveFamily Q o (JointMode Q e o K R' S' r r) → ∀ j p, LiveFamily Q o (JointMode Q e o K R' S' j p) ↔
                (SameRow Q j o ∧ SameRow Q p r) ∨ (SameRow Q j e ∧ SameRow Q p e) ∨
                (SameRow Q j r ∧ (SameRow Q p r ∨ SameRow Q p g)) ∨
                (SameRow Q j t ∧ (SameRow Q p h ∨ SameRow Q p e)))) ∧
          (∀ F', SectionSpan Q e o (fun _ => True) K F' →
              ∃ A' B' C' D' U' V', JointParts Q e o r t g h K R' S' F' A' B' C' D' U' V' ∧
                ∀ G' H' I' J' W' Z', JointParts Q e o r t g h K R' S' F' G' H' I' J' W' Z' →
                  Equivalent A' G' ∧ Equivalent B' H' ∧ Equivalent C' I' ∧ Equivalent D' J' ∧
                  Equivalent U' W' ∧ Equivalent V' Z') ∧
          (∀ U' V', TableAction K U' → TableAction K V' →
            (∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) →
            ((∀ F', JointMode Q e o K R' S' r r F' ↔ JointMode Q e o K U' V' r r F') ↔
              (Equivalent R' U' ∧ Equivalent S' V') ∨ (Equivalent R' V' ∧ Equivalent S' U')) ∧
            ((∀ F', JointMode Q e o K R' S' r r F' ↔ JointMode Q e o K U' V' r r F') ↔
              ∀ F' j p, JointMode Q e o K R' S' j p F' ↔ JointMode Q e o K U' V' j p F')) ∧
          (∀ H', SectionSpan Q e o (fun _ => True) K H' → H' o o →
            (∃ x z, H' x z ∧ ¬ SameRow Q z o) → SectionMove R' H' H' →
            JointMode Q e o K R' S' r r H' ∧ JointWitnesses Q e o r t g h K L R' S' ∧
            ∀ J', SectionSpan Q e o (fun _ => True) K J' →
              (JointMode Q e o K R' S' r r J' ↔ ∃ p, SectionRatio Q e o H' J' p) ∧
              ∀ a b, SectionRatio Q e o H' J' a → SectionRatio Q e o H' J' b → SameRow Q a b) ∧
          (∀ F', SectionSpan Q e o (fun _ => True) K F' →
            (TraceGain Q e o R' S' F' r ↔ SectionMove R' F' F')) ∧
          ∀ F', SectionSpan Q e o (fun _ => True) K F' →
            (TraceGain Q e o R' S' F' h ↔ MotionGain Q e o R' F' g)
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
  refine ⟨r,t,g,h,two,three,neg,opp,particle_trace_distinct w two three neg opp,?_,?_,
    (fun _ _ star ab => particle_joint_critical w kc lp two three star ab),sixth_pair w,?_⟩
  · intro R' S' F' j p jm live
    exact particle_joint_census w kc lp two three four jm live
  · intro R' S' grid
    exact ⟨particle_joint_distinct w kc lp two three four grid,
      particle_joint_cover w kc lp two three four grid⟩
  intro a b ph
  obtain ⟨star,ca,cb,diff,only⟩ := particle_factor_six w ph
  obtain ⟨d,bd,norm,_⟩ := particle_factor_gap w kc lp two three ph
  exact ⟨star,ca,cb,diff,only,⟨d,bd,norm⟩,particle_joint_scalar_actions w kc lp ph,
    particle_joint_reference w kc lp two three four neg opp ph,
    fun _ _ ck dk back => particle_joint_all w kc lp two three four neg opp ph ck dk back⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_factor_return
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_joint_return
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_trace_return
