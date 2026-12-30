import ParticleContrastShell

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

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A change is the signed difference of the observed column ratio
    from the unit. Even a nonzero change at the origin is allowed. -/
def ColumnChange (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop) (x a : X) : Prop :=
  ∃ z, OperatorRead Q e o K 𝓣 x z ∧ IntrinsicSum Q e a z

/-- Compare the accumulated change in the two orders of observation,
    weighting the second change by the spread of the first. -/
def OrderAgreement (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop) : Prop :=
  ∀ x y q s p t a b u l m, hs_read Q e o true e x e o q s →
    hs_read Q e o true e y e o p t →
    ColumnChange Q e o K 𝓣 x a → ColumnChange Q e o K 𝓣 y b →
    am_mul Q e o s b u → am_mul Q e o t a l →
    IntrinsicSum Q a u m → IntrinsicSum Q b l m

theorem particle_order_coordinates (w : rw_marked Q e o f M D₀ P)
    (rd : hs_read Q e o true e x e o q s) :
    Aligned Q e q ∧ Aligned Q e s ∧ IntrinsicSum Q q s e := by
  obtain ⟨j,xx,_⟩ := ap_total w x x
  obtain ⟨_,ej⟩ := (an_group w).reversible.toProbeSum.total e j
  obtain ⟨_,qs,hs,_⟩ := (zonal_coordinate (sign:=true) w xx am_refl ej).mp rd
  have rs := ad_axis w (am_reverse w hs)
  exact ⟨az_diff_axis w rs am_unit (an_swap w qs),rs,qs⟩

theorem particle_order_change (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣) (x : X) :
    (∃ a, ColumnChange Q e o K 𝓣 x a) ∧
    ∀ a, ColumnChange Q e o K 𝓣 x a → Aligned Q e a := by
  constructor
  · obtain ⟨_,_,_,_,_,_,_,_,weights⟩ := (particle_operator_class w kc lp two three four).mp op
    obtain ⟨_,xx,_⟩ := ap_total w x x
    obtain ⟨_,_,_,_,_,_,row⟩ := particle_row_at w kc lp two three xx
    obtain ⟨z,hit⟩ := (particle_operator_read w kc lp two three op weights row).1
    obtain ⟨g,neg,_⟩ := (an_group w).inverse e
    obtain ⟨a,gz⟩ := (an_group w).reversible.toProbeSum.total g z
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    exact ⟨a,z,hit,az_rotate w neg gz (zero z).1⟩
  rintro a ⟨z,⟨G',y,d,out,gy,hit,dz⟩,ea⟩
  have ry := particle_section_aligned w kc (op.2.1 _ _ out).2 gy
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dm,_⟩ :=
    particle_symbols w kc lp two three hit
  have my := particle_reassociate w (am_reverse w dm) dz am_one_left
  exact az_diff_axis w am_unit (am_closed w my ry) ea

/-- Cancelling the common spread terms leaves precisely
    equality of the quadrance-weighted changes. -/
theorem particle_order_cross (w : rw_marked Q e o f M D₀ P)
    (qs : IntrinsicSum Q q s e) (pt : IntrinsicSum Q p t e)
    (sb : am_mul Q e o s b u) (ta : am_mul Q e o t a l)
    (qb : am_mul Q e o q b v) (pa : am_mul Q e o p a z)
    (au : IntrinsicSum Q a u m) :
    IntrinsicSum Q b l m ↔ SameRow Q v z := by
  have group := an_group w
  have vu := ad_right w group qs qb sb am_one_left
  have zl := ad_right w group pt pa ta am_one_left
  obtain ⟨c,lu⟩ := group.reversible.toProbeSum.total l u
  have zc := az_rotate w zl lu au
  constructor
  · intro bl
    have vc := az_rotate w vu (an_swap w lu) bl
    exact group.cancel (an_swap w vc) (an_swap w zc) am_refl
  intro vz
  exact particle_regroup w vu (an_swap w lu) ((ag_rows w vz am_refl am_refl).mpr zc)

/-- Reading first at the critical shell fixes the slope everywhere.
    Its quadrance is invertible. No division by an arbitrary
    observation or its change is needed. -/
theorem particle_order_affine (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣) :
    OrderAgreement Q e o K 𝓣 ↔ ∃ A, Aligned Q e A ∧ ∀ x q s a,
      hs_read Q e o true e x e o q s → ColumnChange Q e o K 𝓣 x a → am_mul Q e o A q a := by
  have change := particle_order_change w kc lp two three four op
  constructor
  · intro agree
    obtain ⟨x,q,s,xx,rx⟩ := particle_contrast_shell w kc lp (count_one w)
    obtain ⟨rq,rs,qs⟩ := particle_order_coordinates w rx
    obtain ⟨_,_,_,eq⟩ := (zonal_coordinate (sign:=true) w xx am_refl two).mp rx
    have nq := fun (h : SameRow Q q o) => am_one_live w ((am_zero w eq).mpr (.inr h))
    obtain ⟨a,ax⟩ := (change x).1
    have ra := (change x).2 a ax
    obtain ⟨A,ah,_⟩ := am_total w ra r
    have aq := am_compose w ah eq (am_one_right w ra)
    refine ⟨A,ad_axis w aq,?_⟩
    intro y p t b ry by'
    obtain ⟨rp,rt,pt⟩ := particle_order_coordinates w ry
    obtain ⟨u,sb,_⟩ := am_total w rs b
    obtain ⟨l,ta,_⟩ := am_total w rt a
    obtain ⟨v,qb,_⟩ := am_total w rq b
    obtain ⟨z,pa,_⟩ := am_total w rp a
    obtain ⟨m,au⟩ := (an_group w).reversible.toProbeSum.total a u
    have bl := agree _ _ _ _ _ _ _ _ _ _ _ rx ry ax by' sb ta au
    have vz := (particle_order_cross w qs pt sb ta qb pa au).mp bl
    obtain ⟨b',ap,_⟩ := am_total w (ad_axis w aq) p
    have qb' := particle_reassociate w (aq_comm w aq rq) ap (aq_comm w pa ra)
    exact am_move w ap am_refl am_refl ((am_cancel w nq qb' qb).mpr (am_rev vz))
  rintro ⟨A,_,profile⟩ x y q s p t a b u l m rx ry ax by' sb ta au
  obtain ⟨rq,_,qs⟩ := particle_order_coordinates w rx
  obtain ⟨rp,_,pt⟩ := particle_order_coordinates w ry
  obtain ⟨v,qb,_⟩ := am_total w rq b
  have aq := profile x q s a rx ax
  have ap := profile y p t b ry by'
  have pa := raq_cross w (aq_comm w aq rq) (aq_comm w ap rp) qb
  exact (particle_order_cross w qs pt sb ta qb pa au).mpr am_refl

#print axioms ColumnChange
#print axioms OrderAgreement
#print axioms particle_order_coordinates
#print axioms particle_order_change
#print axioms particle_order_cross
#print axioms particle_order_affine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
