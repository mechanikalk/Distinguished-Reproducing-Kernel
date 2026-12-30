import ParticleTogetherMinus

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

/-- Suppose the original coupling changes sign under the forward
    motion. Let the trace on its pullback by U have gain l. At a
    preimage under U, the two terms are the negative of the W
    reading and the V reading. Thus W + l times the original gives V
    on the same pair of inputs. -/
theorem particle_together_cycle (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kr : TableAction K R') (ks : TableAction K S') (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v a, R' x u → R' y v → wa Q e f o x y a → wa Q e f o u v a)
    (ih : SectionMove R' I' H') (hj : SectionMove R' H' J')
    (kh : TableAction K (AreaOutput Q e o f H'))
    (ki : TableAction K (AreaOutput Q e o f I'))
    (vw : ∀ x u p, AreaOutput Q e o f J' x u → AreaOutput Q e o f I' u p →
      AreaOutput Q e o f H' x p)
    (wu : ∀ x u p, AreaOutput Q e o f H' x u → AreaOutput Q e o f J' u p →
      AreaOutput Q e o f I' x p)
    (sv : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f I' u p →
      IntrinsicSum Q x p o)
    (c : Coupling Q e o t K Φ) (move : CouplingMove (AreaOutput Q e o f H') Ψ Φ)
    (anti : ∀ x y u v a b, R' x u → R' y v → Φ x y a → Φ u v b → IntrinsicSum Q a b o)
    (odd : ∀ x y u v a b, IntrinsicSum Q x u o → IntrinsicSum Q y v o →
      Φ x y a → Φ u v b → IntrinsicSum Q a b o)
    (right : CoupledTrace Q e o R' S' Ψ l) :
    ∀ x y i j p k a b z,
      AreaOutput Q e o f I' x i → AreaOutput Q e o f I' y j →
      AreaOutput Q e o f J' x p → AreaOutput Q e o f J' y k →
      Φ x y a → Φ i j b → Φ p k z → ∃ h, am_mul Q e o l a h ∧ IntrinsicSum Q z h b := by
  have build : ∀ x p, AreaOutput Q e o f J' x p →
      ∃ s u v m n h, AreaOutput Q e o f H' s x ∧ R' s u ∧ S' s v ∧
        AreaOutput Q e o f H' u m ∧ R' p m ∧
        AreaOutput Q e o f H' v n ∧ R' n h ∧ AreaOutput Q e o f I' h x := by
    intro x p xp
    obtain ⟨s,sx⟩ := kh.onto x
    obtain ⟨u,su⟩ := kr.total s
    obtain ⟨v,sv'⟩ := ks.total s
    obtain ⟨m,pm⟩ := kr.total p
    obtain ⟨n,vn⟩ := kh.total v
    obtain ⟨h,nh⟩ := kr.total n
    have um := particle_closure_move (I':=I') (H':=H') w kc lp kr ks inv area ih
      su pm (wu s x p sx xp)
    have sh := particle_closure_move (I':=H') (H':=J') w kc lp kr ks inv area hj
      ((inv v s).mpr sv') nh vn
    obtain ⟨y,hy⟩ := ki.total h
    have yx := (hs_action_linear w kc lp kh).2.1 (vw s h y sh hy) sx
    exact ⟨s,u,v,m,n,h,sx,su,sv',um,pm,vn,nh,
      ki.respects am_refl ((hs_point_rows w kc lp y x).2.mp yx) hy⟩
  intro x y i j p k a b z xi yj xp yk xa ib pz
  obtain ⟨s,u,v,m,n,h,sx,su,sv',um,pm,vn,nh,hx⟩ := build x p xp
  obtain ⟨s',u',v',m',n',h',sy',su',sv'',um',km,vn',nh',hy⟩ := build y k yk
  obtain ⟨A,mA⟩ := (particle_span w kc two three (c.2.1 m) m').1
  obtain ⟨B,nB⟩ := (particle_span w kc two three (c.2.1 n) n').1
  obtain ⟨C,hC⟩ := (particle_span w kc two three (c.2.1 h) h').1
  have zA := anti p k m m' z A pm km pz mA
  have BC := anti n n' h h' B C nh nh' nB hC
  have Cb := odd h h' i j C b (sv h x i hx xi) (sv h' y j hy yj) hC ib
  have nb := particle_section_rows w kc (c.2.1 n) nB (an_unique w (an_swap w BC) Cb)
  obtain ⟨d,Ab⟩ := (an_group w).reversible.toProbeSum.total A b
  have ld := right s s' u u' v v' a A b d su su' sv' sv''
    ((move s s' x y sx sy' a).mpr xa) ((move u u' m m' um um' A).mpr mA)
    ((move v v' n n' vn vn' b).mpr nb) Ab
  exact ⟨d,ld,az_rotate w zA Ab ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1⟩

/-- Moving the pair forward reverses each of the three readings
    and carries one area map to the next. The same difference
    equation must therefore hold at the next two positions. -/
theorem particle_together_next (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kr : TableAction K R') (ks : TableAction K S') (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v a, R' x u → R' y v → wa Q e f o x y a → wa Q e f o u v a)
    (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (c : Coupling Q e o t K Φ)
    (anti : ∀ x y u v a b, R' x u → R' y v → Φ x y a → Φ u v b → IntrinsicSum Q a b o)
    (step : ∀ x y i j p k a b z,
        AreaOutput Q e o f I' x i → AreaOutput Q e o f I' y j →
        AreaOutput Q e o f J' x p → AreaOutput Q e o f J' y k →
        Φ x y a → Φ i j b → Φ p k z → ∃ h, am_mul Q e o l a h ∧ IntrinsicSum Q z h b) :
    ∀ x y i j p k a b z,
      AreaOutput Q e o f J' x i → AreaOutput Q e o f J' y j →
      AreaOutput Q e o f H' x p → AreaOutput Q e o f H' y k →
      Φ x y a → Φ i j b → Φ p k z → ∃ h, am_mul Q e o l a h ∧ IntrinsicSum Q z h b := by
  intro x y i j p k a b z xi yj xp yk xa ib pz
  obtain ⟨u,xu⟩ := kr.total x
  obtain ⟨v,yv⟩ := kr.total y
  obtain ⟨m,im⟩ := kr.total i
  obtain ⟨n,jn⟩ := kr.total j
  obtain ⟨s,ps⟩ := kr.total p
  obtain ⟨h,kh⟩ := kr.total k
  have um := particle_closure_move (I':=J') (H':=I') w kc lp kr ks inv area ji xu im xi
  have vn := particle_closure_move (I':=J') (H':=I') w kc lp kr ks inv area ji yv jn yj
  have us := particle_closure_move (I':=H') (H':=J') w kc lp kr ks inv area hj xu ps xp
  have vh := particle_closure_move (I':=H') (H':=J') w kc lp kr ks inv area hj yv kh yk
  obtain ⟨A,uA⟩ := (particle_span w kc two three (c.2.1 u) v).1
  obtain ⟨B,mB⟩ := (particle_span w kc two three (c.2.1 m) n).1
  obtain ⟨C,sC⟩ := (particle_span w kc two three (c.2.1 s) h).1
  obtain ⟨D,lD,CD⟩ := step u v m n s h A B C um vn us vh uA mB sC
  obtain ⟨d,ld,_⟩ := am_total w (ad_axis w lD) a
  have dD := ag_distrib w (anti x y u v a A xu yv xa uA) ld lD (am_zero_right w (ad_axis w ld))
  obtain ⟨z',zd⟩ := (an_group w).reversible.toProbeSum.total z d
  have zB := raq_neg_add w (anti p k s h z C ps kh pz sC) dD zd CD
  have bB := anti i j m n b B im jn ib mB
  exact ⟨d,ld,(ag_rows w am_refl am_refl (an_unique w (an_swap w zB) (an_swap w bB))).mp zd⟩

#print axioms particle_together_cycle
#print axioms particle_together_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
