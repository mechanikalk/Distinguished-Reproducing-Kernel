import InternalQuadraticMetric

set_option autoImplicit false
set_option genInjectivity false

-- ParticleAreaOutput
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

/-- Read the change in a section on adding a second input.
    The first argument of the area is the unknown output. -/
def AreaOutput (Q : X → X → Prop) (e o f : X) (H' : X → X → Prop) (x u : X) : Prop :=
  ∀ y, ∃ z a b c d p, IntrinsicSum Q x y z ∧ H' x a ∧ H' y b ∧ H' z c ∧
    wa Q e f o u y d ∧ IntrinsicSum Q a d p ∧ IntrinsicSum Q p b c


/-- The output is determined as soon as it exists. -/
theorem particle_area_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (xu : AreaOutput Q e o f H' x u)
    (xv : AreaOutput Q e o f H' x v) : SameRow Q u v := by
  have law := an_group w
  have compare : ∀ y, ∃ d, wa Q e f o u y d ∧ wa Q e f o v y d := by
    intro y
    obtain ⟨z,a,b,c,d,p,xy,xa,yb,zc,uy,ad,pb⟩ := xu y
    obtain ⟨Z,A,B,C,D,E,xy',xA,yB,zC,vy,aD,eb⟩ := xv y
    have ac := particle_section_single w kc two three ph.1 xA xa
    have bc := particle_section_single w kc two three ph.1 yB yb
    have cc := particle_section_single w kc two three ph.1 zC
      (particle_partner_input w kc ph.1 zc (law.single xy xy'))
    have ep := law.cancel (an_swap w ((ag_rows w am_refl bc cc).mp eb)) (an_swap w pb) am_refl
    exact ⟨d,uy,wa_compat w vy am_refl am_refl
      (law.cancel ((ag_rows w ac am_refl ep).mp aD) ad am_refl)⟩
  obtain ⟨a,uf,vf⟩ := compare f
  obtain ⟨b,ue,ve⟩ := compare e
  obtain ⟨_,bb,_⟩ := law.inverse b
  exact frame_separates w (particle_primitive_basis w) (wa_read w uf) (wa_read w vf)
    (wa_other w (wa_flip w ue bb)) (wa_other w (wa_flip w ve bb))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAreaExpand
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

/-- The extra terms between the two inputs are exactly the
    cross terms of the three existing quadratic readings. -/
theorem particle_area_expand (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H') (ri : Aligned Q e i) (rj : Aligned Q e j)
    (rk : Aligned Q e k) (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b)
    (yu : ap_value Q e o y e u) (yv : ap_value Q e o y f v)
    (au : am_mul Q e o a u A) (av : am_mul Q e o a v B)
    (ub : am_mul Q e o u b C) (bv : am_mul Q e o b v D)
    (left : IntrinsicSum Q A A U) (middle : IntrinsicSum Q B C V)
    (right : IntrinsicSum Q D D W) (cross : Blend Q e o i j k o U V W o d) :
    ∃ z l m n p, IntrinsicSum Q x y z ∧ H' x l ∧ H' y m ∧ H' z n ∧
      IntrinsicSum Q l d p ∧ IntrinsicSum Q p m n := by
  have sum := (an_group w).reversible.toProbeSum.total
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  obtain ⟨z,xy⟩ := sum x y
  obtain ⟨h,ae⟩ := sum a u
  obtain ⟨q,bf⟩ := sum b v
  have ze := ap_add w xa yu xy ae
  have zf := ap_add w xb yv xy bf
  obtain ⟨I,aa,_⟩ := am_total w xa.1 a
  obtain ⟨J,ab,_⟩ := am_total w xa.1 b
  obtain ⟨N,bb,_⟩ := am_total w xb.1 b
  obtain ⟨_,uu,_⟩ := am_total w yu.1 u
  obtain ⟨_,uv,_⟩ := am_total w yu.1 v
  obtain ⟨_,vv,_⟩ := am_total w yv.1 v
  obtain ⟨E,ee,_⟩ := am_total w ze.1 h
  obtain ⟨F,ef,_⟩ := am_total w ze.1 q
  obtain ⟨G,ff,_⟩ := am_total w zf.1 q
  obtain ⟨l,xl,lx⟩ := fit _ _ _ _ _ (particle_tripod_block w xa xb aa ab bb)
  obtain ⟨m,ym,my⟩ := fit _ _ _ _ _ (particle_tripod_block w yu yv uu uv vv)
  obtain ⟨p,ld⟩ := sum l d
  obtain ⟨n,pm⟩ := sum p m
  obtain ⟨_,al⟩ := sum I U
  obtain ⟨_,bm⟩ := sum J V
  obtain ⟨_,cr⟩ := sum N W
  have le := az_expand w ae ae ee aa au (aq_comm w au yu.1) uu left al
  have mi := az_expand w ae bf ef ab av ub uv middle bm
  have rt := az_expand w bf bf ff bb bv (aq_comm w bv yv.1) vv right cr
  have part := particle_blend_add w (particle_blend_swap w ri rj rk (am_null w) lx) cross al bm cr oo ld
  have all := particle_blend_add w part (particle_blend_swap w ri rj rk (am_null w) my) le mi rt oo pm
  exact ⟨z,l,m,n,p,xy,xl,ym,particle_coupling_read w kc ph.1 fit
    (particle_tripod_block w ze zf ee ef ff)
    (particle_blend_swap w (am_closed w ee ze.1) (am_closed w ef zf.1) (am_closed w ff zf.1) (am_null w) all),
    ld,pm⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAreaRead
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

/-- The cross term from a pure square can be doubled on either side. -/
theorem particle_area_double (w : rw_marked Q e o f M D₀ P)
    {f' : X} (ri : Aligned Q e i) (ii : IntrinsicSum Q i i I)
    (ua : am_mul Q e o u a b) (ia : am_mul Q e o I a c)
    (uc : am_mul Q e o u c d) (bb : IntrinsicSum Q b b f') :
    am_mul Q e o i f' d := by
  obtain ⟨_,ib,_⟩ := am_total w ri b
  obtain ⟨_,ih,_⟩ := am_total w ri f'
  have dbl := ad_right w (an_group w) ii ib ib (raq_cross w ua ia uc)
  exact am_move w ih am_refl am_refl ((an_group w).single (ag_distrib w bb ib ib ih) dbl)


/-- The signed area test works against every input. With coefficients
    i, j, k the two output readings are ja + 2kb and the opposite of
    jb + 2ia. No linear map is required as input. -/
theorem particle_area_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H') (ri : Aligned Q e i) (rj : Aligned Q e j)
    (rk : Aligned Q e k) (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (ii : IntrinsicSum Q i i I) (kk : IntrinsicSum Q k k N)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b)
    (pc : ap_value Q e o p e c) (pd : ap_value Q e o p f d)
    (ja : am_mul Q e o j a A) (jb : am_mul Q e o j b B)
    (ia : am_mul Q e o I a C) (kb : am_mul Q e o N b D)
    (sum₁ : IntrinsicSum Q A D c) (sum₂ : IntrinsicSum Q B C h) (inv : IntrinsicSum Q d h o) :
    AreaOutput Q e o f H' x p := by
  intro y
  obtain ⟨u,v,ru,rv,_,vf,step⟩ := particle_frame_at w y
  obtain ⟨yu,yv⟩ := ap_coordinates w step vf ru
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,ua,_⟩ := am_total w ru a
  obtain ⟨m,va,_⟩ := am_total w rv a
  obtain ⟨n,ub,_⟩ := am_total w ru b
  obtain ⟨q,vb,_⟩ := am_total w rv b
  obtain ⟨U,ll⟩ := sum l l
  obtain ⟨V,mn⟩ := sum m n
  obtain ⟨W,qq⟩ := sum q q
  obtain ⟨P₁,uC,_⟩ := am_total w ru C
  obtain ⟨P₂,vD,_⟩ := am_total w rv D
  obtain ⟨P₃,vA,_⟩ := am_total w rv A
  obtain ⟨P₄,uB,_⟩ := am_total w ru B
  obtain ⟨E,uh,_⟩ := am_total w ru h
  obtain ⟨F,vc,_⟩ := am_total w rv c
  obtain ⟨G,ef⟩ := sum E F
  obtain ⟨J,ac⟩ := sum P₁ P₂
  obtain ⟨L₁,jv,_⟩ := am_total w rj V
  have mix := ag_distrib w mn (raq_cross w va ja vA) (raq_cross w ub jb uB) jv
  have total := raq_medial w (an_swap w (ag_distrib w sum₂ uB uC uh))
    (an_swap w (ag_distrib w sum₁ vA vD vc)) ac (an_swap w mix) ef
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have cross : Blend Q e o i j k o U V W o G :=
    ⟨P₁,L₁,P₂,o,J,L₁,particle_area_double w ri ii ua ia uC ll,jv,
      particle_area_double w rk kk vb kb vD qq,am_zero_left,ac,(zero L₁).2,total⟩
  obtain ⟨z,s,t,r',p',xy,xs,yt,zr,sg,pt⟩ := particle_area_expand w kc ph ri rj rk fit xa xb yu yv
    (aq_comm w ua xa.1) (aq_comm w va xa.1) ub (aq_comm w vb xb.1) ll mn qq cross
  exact ⟨z,s,t,r',G,p',xy,xs,yt,zr,
    area_right w (area_scale_right w (wa_flip w (wa_second w pd) inv) (am_one_right w ru) uh)
      (area_scale_right w (wa_first w pc) vf vc) step ef,sg,pt⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAreaTotal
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

/-- Form the two readings before imposing any comparison of maps. -/
theorem particle_area_build (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H') (ri : Aligned Q e i) (rj : Aligned Q e j)
    (rk : Aligned Q e k) (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (ii : IntrinsicSum Q i i I) (kk : IntrinsicSum Q k k N)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b)
    (ja : am_mul Q e o j a A) (jb : am_mul Q e o j b B) :
    ∃ p c d C D h, AreaOutput Q e o f H' x p ∧
      ap_value Q e o p e c ∧ ap_value Q e o p f d ∧
      am_mul Q e o I a C ∧ am_mul Q e o N b D ∧
      IntrinsicSum Q A D c ∧ IntrinsicSum Q B C h ∧ IntrinsicSum Q d h o := by
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨C,ia,_⟩ := am_total w (an_sum_axis w ri ri ii) a
  obtain ⟨D,kb,_⟩ := am_total w (an_sum_axis w rk rk kk) b
  obtain ⟨c,ac⟩ := sum A D
  obtain ⟨h,bh⟩ := sum B C
  obtain ⟨d,_,dh⟩ := (an_group w).inverse h
  have rc := an_sum_axis w (am_closed w ja xa.1) (am_closed w kb xb.1) ac
  have rh := an_sum_axis w (am_closed w jb xb.1) (am_closed w ia xa.1) bh
  obtain ⟨p,_,_,_,df,cd⟩ := particle_frame_make w rc (az_diff_axis w rh (am_null w) (an_swap w dh))
  obtain ⟨pc,pd⟩ := ap_coordinates w cd df rc
  have hit := particle_area_read w kc ph ri rj rk fit ii kk xa xb pc pd ja jb ia kb ac bh dh
  exact ⟨p,c,d,C,D,h,hit,pc,pd,ia,kb,ac,bh,dh⟩


/-- Every quadratic yields an output at every point, including for
    a zero or singular quadratic. Uniqueness is equality of rows. -/
theorem particle_area_total (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (x : X) :
    ∃ p, AreaOutput Q e o f H' x p ∧ ∀ q, AreaOutput Q e o f H' x q → SameRow Q q p := by
  obtain ⟨i,j,k,ri,rj,rk,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  obtain ⟨a,b,_,_,_,xa,xb,_⟩ := particle_tripod_point w x
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨I,ii⟩ := sum i i
  obtain ⟨N,kk⟩ := sum k k
  obtain ⟨A,ja,_⟩ := am_total w rj a
  obtain ⟨B,jb,_⟩ := am_total w rj b
  obtain ⟨p,_,_,_,_,_,hit,_⟩ := particle_area_build w kc ph ri rj rk fit ii kk xa xb ja jb
  exact ⟨p,hit,fun _ test => particle_area_unique w kc two three ph test hit⟩


/-- In the unit mean case the two output readings determine two
    simple sums, including the sign in the second one. -/
theorem particle_area_coords (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (ri : Aligned Q e i) (rk : Aligned Q e k)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i e k o)
    (ii : IntrinsicSum Q i i I) (kk : IntrinsicSum Q k k N)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b)
    (xp : AreaOutput Q e o f H' x p) :
    ∃ c d C D h, ap_value Q e o p e c ∧ ap_value Q e o p f d ∧
      am_mul Q e o I a C ∧ am_mul Q e o N b D ∧
      IntrinsicSum Q a D c ∧ IntrinsicSum Q b C h ∧ IntrinsicSum Q d h o := by
  obtain ⟨q,c,d,C,D,h,hit,qc,qd,ia,kb,ac,bh,dh⟩ :=
    particle_area_build w kc ph ri am_unit rk fit ii kk xa xb am_one_left am_one_left
  have eq := particle_area_unique w kc two three ph hit xp
  exact ⟨c,d,C,D,h,ap_compat w qc eq am_refl am_refl,
    ap_compat w qd eq am_refl am_refl,ia,kb,ac,bh,dh⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAreaOrder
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

/-- Keep both output coordinates of the composite, with all the
    diagonal products on the left. This avoids divisions, even if
    either quadratic is singular. -/
theorem particle_area_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (ri : Aligned Q e i) (rk : Aligned Q e k)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i e k o)
    (ii : IntrinsicSum Q i i I) (kk : IntrinsicSum Q k k N)
    (pi : PowerSpace Q e o K r I') (rj : Aligned Q e j) (rl : Aligned Q e l)
    (other : PlaneFit Q e o I' (BlockTwo Q e o f) j e l o)
    (jj : IntrinsicSum Q j j J) (ll : IntrinsicSum Q l l W)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b)
    (ia : am_mul Q e o I a A) (nb : am_mul Q e o N b B)
    (ja : am_mul Q e o J a C) (wb : am_mul Q e o W b D)
    (ab : IntrinsicSum Q a B u) (ba : IntrinsicSum Q b A v)
    (wa' : am_mul Q e o W A E) (jb : am_mul Q e o J B F)
    (xy : AreaOutput Q e o f H' x y) (yz : AreaOutput Q e o f I' y z) :
    ∃ c d, ap_value Q e o z e c ∧ ap_value Q e o z f d ∧
      (∃ s, IntrinsicSum Q c E s ∧ IntrinsicSum Q s D u) ∧
      (∃ t, IntrinsicSum Q d F t ∧ IntrinsicSum Q t C v) := by
  have law := an_group w
  obtain ⟨_,q,_,_,h,ye,yq,ia',nb',ab',ba',qh⟩ :=
    particle_area_coords w kc two three ph ri rk fit ii kk xa xb xy
  have au := law.single ((ag_rows w am_refl (am_congr w nb' nb am_refl am_refl) am_refl).mp ab') ab
  have hv := law.single ((ag_rows w am_refl (am_congr w ia' ia am_refl am_refl) am_refl).mp ba') ba
  have qv := (ag_rows w am_refl hv am_refl).mp qh
  obtain ⟨c,d,U,_,p,zc,zd,ju,wq,uc,qp,dp⟩ :=
    particle_area_coords w kc two three pi rj rl other jj ll (ap_compat w ye am_refl am_refl au) yq yz
  obtain ⟨_,wv,_⟩ := am_total w (ad_axis w wb) v
  have inv := ag_distrib w qv wq wv (am_zero_right w (ad_axis w wb))
  have back := ro_back w uc inv
  have de := an_swap w (ag_distrib w ba wb wa' wv)
  obtain ⟨s,ce⟩ := law.reversible.toProbeSum.total c E
  obtain ⟨t,df⟩ := law.reversible.toProbeSum.total d F
  obtain ⟨h',du⟩ := law.reversible.toProbeSum.total d U
  have flipped := defect_assoc w du (an_swap w qp) dp
  have eq := an_unique w (an_swap w flipped) qv
  have du' := (ag_rows w am_refl am_refl eq).mp du
  exact ⟨c,d,zc,zd,⟨s,ce,defect_assoc w ce de back⟩,
    ⟨t,df,defect_assoc w df (an_swap w (ag_distrib w ab ja jb ju)) du'⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAreaBalance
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

/-- In one coordinate, add the two composition orders. The
    off-diagonal terms exchange places and cancel. Adding the
    square then cancels the three remaining products. -/
theorem particle_area_balance (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (jk : IntrinsicSum Q J W h) (ih : IntrinsicSum Q I h o)
    (ia : am_mul Q e o I a A) (ja : am_mul Q e o J a C)
    (ab : IntrinsicSum Q a B u) (ad : IntrinsicSum Q a D v)
    (isq : am_mul Q e o I A E) (wi : am_mul Q e o W A F) (ij : am_mul Q e o I C G)
    (sq : ∃ m, IntrinsicSum Q s E m ∧ IntrinsicSum Q m B u)
    (first : ∃ m, IntrinsicSum Q p F m ∧ IntrinsicSum Q m D u)
    (second : ∃ m, IntrinsicSum Q q G m ∧ IntrinsicSum Q m B v)
    (pq : IntrinsicSum Q p q x) (xs : IntrinsicSum Q x s y) :
    am_mul Q e o t a y := by
  have law := an_group w
  have sum := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨_,se,mb⟩ := sq
  have sa := (ag_rows w am_refl am_refl (law.cancel (an_swap w mb) (an_swap w ab) am_refl)).mp se
  obtain ⟨l,pf,ld⟩ := first
  obtain ⟨m,qg,mb'⟩ := second
  obtain ⟨n,lm⟩ := sum l m
  obtain ⟨_,db⟩ := sum D B
  obtain ⟨_,uv⟩ := sum u v
  obtain ⟨_,aa⟩ := sum a a
  have twice := law.cancel (an_swap w (raq_medial w ld mb' lm db uv))
    (an_swap w (raq_medial w ab ad aa (an_swap w db) uv)) am_refl
  obtain ⟨b,ha,_⟩ := am_total w (an_sum_axis w (ad_axis w ja) (ad_axis w wi) jk) A
  have fg := an_swap w (ad_right w law jk (raq_cross w ia ja ij) wi ha)
  have eb := ad_right w law ih isq ha am_zero_left
  have xn := raq_medial w pf qg pq fg lm
  have xa := (ag_rows w am_refl am_refl twice).mp xn
  obtain ⟨_,dbl,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) a
  have dbl' := am_move w dbl am_refl am_refl (law.single ((ri_double w two).mp dbl) aa)
  obtain ⟨_,ta,_⟩ := am_total w (an_sum_axis w (ad_axis w dbl) am_unit three) a
  have total := ad_right w law three dbl' am_one_left ta
  exact am_move w ta am_refl am_refl (am_rev (law.single (zero y).2
    (raq_medial w xa sa xs (an_swap w eb) total)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAreaSum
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

/-- The square plus the two composition orders acts by the count
    of readings in the cycle. The coefficient c is still free here. -/
theorem particle_area_sum (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o)
    (pi : PowerSpace Q e o K r I') (ri : Aligned Q e i) (rk : Aligned Q e k)
    (other : PlaneFit Q e o I' (BlockTwo Q e o f) i e k o)
    (ik : IntrinsicSum Q i k h) (ch : IntrinsicSum Q c h o)
    (xu : AreaOutput Q e o f H' x u) (xv : AreaOutput Q e o f I' x v)
    (us : AreaOutput Q e o f H' u s) (up : AreaOutput Q e o f I' u p)
    (vq : AreaOutput Q e o f H' v q)
    (pq : IntrinsicSum Q p q y) (ys : IntrinsicSum Q y s z) :
    am_mul Q e o t x z := by
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨I,cc⟩ := sum c c
  obtain ⟨J,ii⟩ := sum i i
  obtain ⟨W,kk⟩ := sum k k
  obtain ⟨l,hh⟩ := sum h h
  have jw := raq_medial w ik ik ii kk hh
  have il := raq_neg_add w ch ch cc hh
  have rI := an_sum_axis w rc rc cc
  have rJ := an_sum_axis w ri ri ii
  have rW := an_sum_axis w rk rk kk
  obtain ⟨a,b,_,_,_,xa,xb,_⟩ := particle_tripod_point w x
  obtain ⟨A,ia,_⟩ := am_total w rI a
  obtain ⟨B,ib,_⟩ := am_total w rI b
  obtain ⟨C,ja,_⟩ := am_total w rJ a
  obtain ⟨D,wb,_⟩ := am_total w rW b
  obtain ⟨_,ab⟩ := sum a B
  obtain ⟨_,ba⟩ := sum b A
  obtain ⟨_,ad⟩ := sum a D
  obtain ⟨_,bc⟩ := sum b C
  obtain ⟨_,ia',_⟩ := am_total w rI A
  obtain ⟨_,ib',_⟩ := am_total w rI B
  obtain ⟨_,wa',_⟩ := am_total w rW A
  obtain ⟨_,jb',_⟩ := am_total w rJ B
  obtain ⟨_,ic',_⟩ := am_total w rI C
  obtain ⟨_,id',_⟩ := am_total w rI D
  obtain ⟨U,V,se,sf,s₁,s₂⟩ := particle_area_order w kc two three
    ph rc rc fit cc cc ph rc rc fit cc cc xa xb ia ib ia ib ab ba ia' ib' xu us
  obtain ⟨E,F,pe,pf,p₁,p₂⟩ := particle_area_order w kc two three
    ph rc rc fit cc cc pi ri rk other ii kk xa xb ia ib ja wb ab ba wa' jb' xu up
  obtain ⟨G,H,qe,qf,q₁,q₂⟩ := particle_area_order w kc two three
    pi ri rk other ii kk ph rc rc fit cc cc xa xb ja wb ia ib ad bc ic' id' xv vq
  obtain ⟨m,eg⟩ := sum E G
  obtain ⟨n,fh⟩ := sum F H
  obtain ⟨_,mu⟩ := sum m U
  obtain ⟨_,nv⟩ := sum n V
  have ta := particle_area_balance w two three jw il ia ja ab ad ia' wa' ic' s₁ p₁ q₁ eg mu
  have tb := particle_area_balance w two three (an_swap w jw) il ib wb ba bc ib' jb' id' s₂ p₂ q₂ fh nv
  obtain ⟨_,tx,_⟩ := am_total w (ad_axis w ta) x
  exact am_move w tx am_refl am_refl (frame_separates w (particle_primitive_basis w)
    (ap_linear w xa tx ta) (ap_add w (ap_add w pe qe pq eg) se ys mu)
    (ap_linear w xb tx tb) (ap_add w (ap_add w pf qf pq fh) sf ys nv))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAreaSquare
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

/-- For an exchange-symmetric seed, the two diagonal defects of
    the square are both (2c)². The off-diagonal terms cancel. -/
theorem particle_area_square (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o)
    (dbl : IntrinsicSum Q c c I) (ii : am_mul Q e o I I d)
    (xu : AreaOutput Q e o f H' x u) (us : AreaOutput Q e o f H' u s)
    (dx : am_mul Q e o d x y) : IntrinsicSum Q s y x := by
  have law := an_group w
  have sum := law.reversible.toProbeSum.total
  obtain ⟨a,b,_,_,_,xa,xb,_⟩ := particle_tripod_point w x
  obtain ⟨A,ia,_⟩ := am_total w (ad_axis w ii) a
  obtain ⟨B,ib,_⟩ := am_total w (ad_axis w ii) b
  obtain ⟨_,da,_⟩ := am_total w (ad_axis w dx) a
  obtain ⟨_,db,_⟩ := am_total w (ad_axis w dx) b
  obtain ⟨_,ab⟩ := sum a B
  obtain ⟨_,ba⟩ := sum b A
  obtain ⟨_,_,se,sf,⟨_,sa,mb⟩,⟨_,sb,na⟩⟩ := particle_area_order w kc two three
    ph rc rc fit dbl dbl ph rc rc fit dbl dbl xa xb ia ib ia ib ab ba
    (particle_reassociate w ii ia da) (particle_reassociate w ii ib db) xu us
  have eq₁ := law.cancel (an_swap w mb) (an_swap w ab) am_refl
  have eq₂ := law.cancel (an_swap w na) (an_swap w ba) am_refl
  obtain ⟨z,sy⟩ := sum s y
  have zx := frame_separates w (particle_primitive_basis w)
    (ap_add w se (ap_linear w xa dx da) sy ((ag_rows w am_refl am_refl eq₁).mp sa)) xa
    (ap_add w sf (ap_linear w xb dx db) sy ((ag_rows w am_refl am_refl eq₂).mp sb)) xb
  exact (ag_rows w am_refl am_refl zx).mp sy

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAreaScale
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

/-- Matching the square to the orbit count is equivalent to
    the same scalar equation as the two earlier tests. -/
theorem particle_area_scale (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o) :
    ((∃ u s, AreaOutput Q e o f H' e u ∧ AreaOutput Q e o f H' u s ∧ am_mul Q e o t e s) →
      ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) ∧
    ((∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) →
      ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) := by
  have law := an_group w
  have rr := an_sum_axis w am_unit am_unit two
  have rt := an_sum_axis w rr am_unit three
  obtain ⟨I,dbl⟩ := law.reversible.toProbeSum.total c c
  have rc' := (ri_double w two).mpr dbl
  obtain ⟨h,rg,_⟩ := am_total w rr g
  have rh := ag_distrib w neg (am_one_right w rr) rg (am_zero_right w rr)
  have th := ro_back w (an_swap w three) rh
  constructor
  · rintro ⟨u,s,eu,us,sq⟩
    obtain ⟨i,cc,_⟩ := am_total w rc c
    obtain ⟨j,ri,_⟩ := am_total w rr i
    obtain ⟨k,rj,_⟩ := am_total w rr j
    have ii := am_compose w rc' (raq_cross w rc' cc ri) rj
    have st := am_congr w sq (am_one_right w rt) am_refl am_refl
    have sk := particle_area_square w kc two three ph rc fit dbl ii eu us
      (am_one_right w (am_closed w rj (am_closed w ri (am_closed w cc rc))))
    have kh := law.cancel ((ag_rows w st am_refl am_refl).mp sk) th am_refl
    exact ⟨i,cc,am_move w ri am_refl am_refl ((am_cancel w (ri_two_live w two) rj rg).mpr kh)⟩
  rintro ⟨i,cc,ri⟩ a u s au us
  have ii := am_compose w rc' (raq_cross w rc' cc ri) rg
  obtain ⟨_,ha,_⟩ := am_total w (am_closed w rg (an_axis w neg).1) a
  obtain ⟨_,ta,_⟩ := am_total w rt a
  have hit := particle_area_square w kc two three ph rc fit dbl ii au us ha
  have ref := ad_right w law th ta ha am_one_left
  exact am_move w ta am_refl am_refl (law.cancel (an_swap w ref) (an_swap w hit) am_refl)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAreaCompare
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

/-- One cancellation at the unit recovers the scalar equation.
    The equation in turn forces cancellation on the whole plane. -/
theorem particle_area_compare (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o)
    (pi : PowerSpace Q e o K r I') (ri : Aligned Q e i) (rk : Aligned Q e k)
    (other : PlaneFit Q e o I' (BlockTwo Q e o f) i e k o)
    (ik : IntrinsicSum Q i k h) (ch : IntrinsicSum Q c h o) :
    (∀ a u v s p q b d, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f H' u s → AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q →
      IntrinsicSum Q p q b → IntrinsicSum Q b s d → am_mul Q e o t a d) ∧
    ((∃ u v p q, AreaOutput Q e o f H' e u ∧ AreaOutput Q e o f I' e v ∧
      AreaOutput Q e o f I' u p ∧ AreaOutput Q e o f H' v q ∧ IntrinsicSum Q p q o) ↔ ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) ∧
    ((∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) →
      (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
      ∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) := by
  have law := an_group w
  have sum := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have count : ∀ a u v s p q b d, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f H' u s → AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q →
      IntrinsicSum Q p q b → IntrinsicSum Q b s d → am_mul Q e o t a d := by
    intro a u v s p q b d au av us up vq pq bs
    exact particle_area_sum w kc two three ph rc fit pi ri rk other ik ch au av us up vq pq bs
  have scale := particle_area_scale w kc two three neg ph rc fit
  have cancel : (∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) →
      ∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o := by
    intro eq a u v p q au av up vq
    obtain ⟨s,us,_⟩ := particle_area_total w kc two three ph u
    obtain ⟨b,pq⟩ := sum p q
    obtain ⟨d,bs⟩ := sum b s
    have td := count a u v s p q b d au av us up vq pq bs
    have ds := am_congr w td (scale.2 eq a u s au us) am_refl am_refl
    have bo := law.cancel (an_swap w bs) (zero s).2 ds
    exact (ag_rows w am_refl am_refl bo).mp pq
  refine ⟨count,⟨?_,?_⟩,fun eq => ⟨scale.2 eq,cancel eq⟩⟩
  · rintro ⟨u,v,p,q,eu,ev,up,vq,pq⟩
    obtain ⟨s,us,_⟩ := particle_area_total w kc two three ph u
    exact scale.1 ⟨u,s,eu,us,count e u v s p q o s eu ev us up vq pq (zero s).1⟩
  intro eq
  obtain ⟨u,eu,_⟩ := particle_area_total w kc two three ph e
  obtain ⟨v,ev,_⟩ := particle_area_total w kc two three pi e
  obtain ⟨p,up,_⟩ := particle_area_total w kc two three pi u
  obtain ⟨q,vq,_⟩ := particle_area_total w kc two three ph v
  exact ⟨u,v,p,q,eu,ev,up,vq,cancel eq e u v p q eu ev up vq⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAreaNeighbor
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

/-- On the rotated section, the mean still reads the unit.
    Its two pure coefficients sum to the opposite of the old one. -/
theorem particle_area_neighbor (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (mn : IntrinsicSum Q m n g)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o)
    (unit : CyclicMean Q e o t x y z H' e)
    (pi : PowerSpace Q e o K r I') (move : SectionMove R' I' H') :
    (∀ a u v s p q b d, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f H' u s → AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q →
      IntrinsicSum Q p q b → IntrinsicSum Q b s d → am_mul Q e o t a d) ∧
    ((∃ u v p q, AreaOutput Q e o f H' e u ∧ AreaOutput Q e o f I' e v ∧
      AreaOutput Q e o f I' u p ∧ AreaOutput Q e o f H' v q ∧ IntrinsicSum Q p q o) ↔ ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) ∧
    ((∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) →
      (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
      ∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) := by
  have mean := ((particle_cyclic_mean w kc lp two three neg ck dk back xy xz).2.1
    I' H' ph move e).mpr unit
  obtain ⟨i,j,k,ri,rj,rk,fitted⟩ := (particle_block_complete w kc two three pi.1).2.2.1 pi.2
  have ej := (mixed I' i j k pi ri rj rk fitted e).mp mean
  have other : PlaneFit Q e o I' (BlockTwo Q e o f) i e k o := by
    intro u A B C D block
    obtain ⟨_,hit,blend⟩ := fitted u A B C D block
    exact ⟨_,hit,particle_blend_move w blend ⟨am_refl,am_rev ej,am_refl,am_refl⟩⟩
  obtain ⟨ei,fk⟩ := particle_tripod_ends w kc pi other
  obtain ⟨_,_,_,eu,fv,uv,cp⟩ := particle_tripod_neighbor w kc first second fr gr aa bb neg mn ph rc fit ck move
  have ui := particle_section_single w kc two three pi.1 eu ei
  have vk := particle_section_single w kc two three pi.1 fv fk
  exact particle_area_compare w kc two three neg ph rc fit pi ri rk other
    ((ag_rows w ui vk am_refl).mp uv) cp

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAreaRoot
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

/-- Both signs are realized by the independent phase construction.
    A matching square forces one of those two rows. -/
theorem particle_area_root (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (neg : IntrinsicSum Q e g o) :
    (∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) ↔
    ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
      ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e := by
  have forward : ∀ c, (∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
      ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) →
      ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g := by
    rintro c ⟨C,star,opp,h,ab,rh⟩
    have ra := am_star_axis w star
    obtain ⟨i,aa,_⟩ := am_total w ra c
    have ih := ag_distrib w opp aa ab (am_zero_right w ra)
    obtain ⟨_,ri,_⟩ := am_total w (ad_axis w rh) i
    have back := ag_distrib w (an_swap w ih) rh ri (am_zero_right w (ad_axis w rh))
    exact ⟨i,aa,am_move w ri am_refl am_refl (an_unique w back neg)⟩
  refine ⟨?_,forward c⟩
  rintro ⟨i,cc,ri⟩
  obtain ⟨a,b,_,ab,_,_,_,roots⟩ := particle_tripod_phase w two neg
  obtain ⟨_,aa,ra⟩ := forward a ((roots a).mpr (.inl am_refl))
  have ai := (am_cancel w (ri_two_live w two) ra ri).mpr am_refl
  apply (roots c).mpr
  rcases rr_square_split w (am_move w aa am_refl am_refl ai) cc with eq|ac
  · exact .inl (am_rev eq)
  exact .inr (an_unique w ac ab)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAreaSelect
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

/-- Compare the old selection with a single evaluation of the two
    orders. Every quadratic has a neighbor and unique area outputs
    before any use of perpendicularity or the displacement test. -/
theorem particle_area_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (mn : IntrinsicSum Q m n g)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ef : T' e f)
    (select : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
      PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
        ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
          ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e) :
    (∀ H' a, PowerSpace Q e o K r H' → ∃ p, AreaOutput Q e o f H' a p ∧
      ∀ q, AreaOutput Q e o f H' a q → SameRow Q q p) ∧
    (∀ H', PowerSpace Q e o K r H' → ∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H') ∧
    ∀ H' I', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e → SectionMove T' H' H' →
      PowerSpace Q e o K r I' → SectionMove R' I' H' →
      (∀ a u v s p q b d, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
        AreaOutput Q e o f H' u s → AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q →
        IntrinsicSum Q p q b → IntrinsicSum Q b s d → am_mul Q e o t a d) ∧
      (CyclicAxis Q e o r t K x y z R' T' H' ↔
        ∃ u v p q, AreaOutput Q e o f H' e u ∧ AreaOutput Q e o f I' e v ∧
          AreaOutput Q e o f I' u p ∧ AreaOutput Q e o f H' v q ∧ IntrinsicSum Q p q o) ∧
      (CyclicAxis Q e o r t K x y z R' T' H' →
        (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
        ∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
          AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) := by
  refine ⟨fun _ a ph => particle_area_total w kc two three ph a,?_,?_⟩
  · intro H' ph
    obtain ⟨I',pi,pull⟩ := particle_space_pull (particle_power_space w kc lp r) ck cl ph
    exact ⟨I',pi,fun {_ _} uv h => pull _ _ h uv⟩
  intro H' I' ph unit fixed pi move
  obtain ⟨c,rc,fit⟩ := particle_tripod_form w kc two three mixed ef ph unit fixed
  obtain ⟨count,test,all⟩ := particle_area_neighbor w kc lp two three neg ck dk back xy xz mn first second fr gr aa bb mixed
    ph rc fit unit pi move
  have forced := fun axis => particle_tripod_equation w kc two three neg select H' c axis
    (particle_tripod_ends w kc ph fit).1
  exact ⟨count,⟨fun axis => test.mpr (forced axis),
    fun hit => (select H').mpr ⟨ph,c,fit,(particle_area_root w two neg).mp (test.mp hit)⟩⟩,
    fun axis => all (forced axis)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAreaFrame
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

/-- Changing the first reading separates any two tables when the
    first quadratic has nonzero length. Within each first reading,
    orthogonality separates the tables. -/
theorem particle_area_distinguish (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (low : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o F' H' x) H')
    (high : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o G' H' x) H') :
    ∀ H' I' d, PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
        ColumnPair Q e o K r H' H' d → ¬ SameRow Q d o →
        (¬ ∀ a, Equivalent (OuterReading Q e o F' H' a) (OuterReading Q e o G' I' a)) ∧
        (ColumnPair Q e o K r I' H' o →
          (¬ ∀ a, Equivalent (OuterReading Q e o F' H' a) (OuterReading Q e o F' I' a)) ∧
          (¬ ∀ a, Equivalent (OuterReading Q e o G' H' a) (OuterReading Q e o G' I' a))) := by
  intro H' I' d ph pi hh live
  constructor
  · intro same
    have blank : ∀ y, H' y o := by
      intro y
      obtain ⟨b,hb⟩ := (particle_span w kc two three ph.1 y).1
      have basis := particle_primitive_basis w
      obtain ⟨a,c,ga,_,ac⟩ := (same e y b).mp ⟨e,b,(first e e).mpr basis.2.1,hb,am_one_left⟩
      have ao := ap_unique w ((second e a).mp ga) basis.2.2.2
      exact particle_section_rows w kc ph.1 hb ((am_zero w ac).mpr (.inl ao))
    exact live (particle_metric_single w kc lp two three all ph hh ((particle_metric_separation w kc lp two three all ph).mpr blank H' ph))
  intro ih
  have apart : ¬ Equivalent H' I' :=
    fun eq => live (particle_metric_single w kc lp two three all ph (particle_metric_move hh eq am_refl) ih)
  have test : ∀ U', (∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o U' H' x) H') →
      ¬ ∀ a, Equivalent (OuterReading Q e o U' H' a) (OuterReading Q e o U' I' a) := by
    intro U' read same
    apply apart
    intro y z
    exact ⟨fun hit => (read I' pi y z).mp ((same x y z).mp ((read H' ph y z).mpr hit)),
      fun hit => (read H' ph y z).mp ((same x y z).mpr ((read I' pi y z).mpr hit))⟩
  exact ⟨test F' low,test G' high⟩


/-- The same frame carries the two return gains and every area comparison. -/
theorem particle_area_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (td : am_mul Q e o t d e) (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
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
      let exchange := fun T' : X → X → Prop =>
        TableAction K T' ∧ TableAction L T' ∧ T' e f ∧ T' f e ∧
        ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)
      (∃ T', exchange T') ∧ ∀ T', exchange T' →
        ((∀ H' a, PowerSpace Q e o K r H' → ∃ p, AreaOutput Q e o f H' a p ∧
            ∀ q, AreaOutput Q e o f H' a q → SameRow Q q p) ∧
          (∀ H', PowerSpace Q e o K r H' → ∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H') ∧
          ∀ H' I', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e → SectionMove T' H' H' →
            PowerSpace Q e o K r I' → SectionMove R' I' H' →
            (∀ a u v s p q b d, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
              AreaOutput Q e o f H' u s → AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q →
              IntrinsicSum Q p q b → IntrinsicSum Q b s d → am_mul Q e o t a d) ∧
            (CyclicAxis Q e o r t K x y z R' T' H' ↔
              ∃ u v p q, AreaOutput Q e o f H' e u ∧ AreaOutput Q e o f I' e v ∧
                AreaOutput Q e o f I' u p ∧ AreaOutput Q e o f H' v q ∧ IntrinsicSum Q p q o) ∧
            (CyclicAxis Q e o r t K x y z R' T' H' →
              (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
              ∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
                AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o)) ∧
        (∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
          ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
          CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
          PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
          PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
          U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
          (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') ∧
          ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
            (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
              FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V')) ∧
        (∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
        (∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
          PartnerRead Q e o Z' H' (SectionScale Q e o g H')) ∧
        ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
          SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
          Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t B') ∧
          (∃ V', SplitMotion Q K I' V') ∧ (∃ W', SplitMotion Q K J' W') ∧
          (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
            (∀ x, SectionAdd Q (SectionScale Q e o a H')
              (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
            SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) ∧
          ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
          ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
          ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
          ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
            ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
            ColumnPair Q e o K r J' J' l) := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,_,_,_,
    low,high,_,_,mixed,_,_,
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
      _,_,_,_,_,_,_,_,_,laws,_,_,s,_,_,_,six,_,_,_,_,read,_⟩,_⟩ :=
    particle_metric_frame w kc lp two three four neg opp ph tp tl rl gap roots td aa bb mn mm nn prod me ne diff
  have basis := particle_primitive_basis w
  obtain ⟨_,_,_,_,_,_,_,T',tk,tl',ef,fe,swap⟩ := particle_primitive_swap w kc lp basis first second
  obtain ⟨Z',rev,cells,pin⟩ := (particle_reverse_all w kc lp basis.2.1).mp basis
  have unique := particle_cyclic_unique w kc two three neg mn mm nn prod td row left right
  have bx := particle_line_unit_product w kc two three pb.1 fg hf.2.2 hg.2.2
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low.2.1,high.2.1,
    particle_area_distinguish w kc lp two three first second laws.1
      (x:=x) (fun H' ph => (low.2.1 H' ph).2) (fun H' ph => (high.2.1 H' ph).2),⟨T',tk,tl',ef,fe,swap⟩,?_⟩
  rintro V' ⟨_,_,hit,_,exchange⟩
  have joint := particle_tripod_joint w kc lp two three four neg mn fr gr aa bb first second
    six laws.1 read pb fg test.2.1 test.1 cl mixed hit exchange rev cells pin dual.1
    back xy xz unique bx ((test.2.1 xy e).mp bx) ((dual.2.1 xz e).mp bx)
  exact ⟨particle_area_select w kc lp two three neg test.1 dual.1 cl back xy xz mn first second
    fr gr aa bb mixed hit joint.1,joint.2.2⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleAreaReturn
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

/-- At each admitted unit the two composition orders detect the perpendicular triples. The threefold scale and the phase gap use the same unit. -/
theorem particle_area_return (given : (∃ x y, Q x y) ∧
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
        (∃ z, IntrinsicSum Q b z a ∧ NormAt Q e o z t ∧
          ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
            (R : (α → X) → (α → X) → Prop), IndexSum Q o I F ∧ GraphNull Q e o K L z I F R) ∧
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
          let exchange := fun T' : X → X → Prop =>
            TableAction K T' ∧ TableAction L T' ∧ T' e f ∧ T' f e ∧
            ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)
          (∃ T', exchange T') ∧ ∀ T', exchange T' →
            ((∀ H' a, PowerSpace Q e o K r H' → ∃ p, AreaOutput Q e o f H' a p ∧
                ∀ q, AreaOutput Q e o f H' a q → SameRow Q q p) ∧
              (∀ H', PowerSpace Q e o K r H' → ∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H') ∧
              ∀ H' I', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e → SectionMove T' H' H' →
                PowerSpace Q e o K r I' → SectionMove R' I' H' →
                (∀ a u v s p q b d, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
                  AreaOutput Q e o f H' u s → AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q →
                  IntrinsicSum Q p q b → IntrinsicSum Q b s d → am_mul Q e o t a d) ∧
                (CyclicAxis Q e o r t K x y z R' T' H' ↔
                  ∃ u v p q, AreaOutput Q e o f H' e u ∧ AreaOutput Q e o f I' e v ∧
                    AreaOutput Q e o f I' u p ∧ AreaOutput Q e o f H' v q ∧ IntrinsicSum Q p q o) ∧
                (CyclicAxis Q e o r t K x y z R' T' H' →
                  (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
                  ∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
                    AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o)) ∧
            (∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
              ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
              CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
              PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
              PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
              U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
              (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') ∧
              ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
                (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
                  FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V')) ∧
            (∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
            (∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
              PartnerRead Q e o Z' H' (SectionScale Q e o g H')) ∧
            ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
              SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
              Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t B') ∧
              (∃ V', SplitMotion Q K I' V') ∧ (∃ W', SplitMotion Q K J' W') ∧
              (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
                (∀ x, SectionAdd Q (SectionScale Q e o a H')
                  (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
                SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) ∧
              ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
              ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
              ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
              ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
                ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
                ColumnPair Q e o K r J' J' l)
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
  exact ⟨ca,cb,⟨z,bz,norm,graph⟩,m,n,aa,bb,me,ne,dist,mm,nn,mn,roots,
    particle_area_frame w kc lp two three four neg opp ph tp tl rl gap roots td aa bb mg mm nn mn me ne dist⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureShift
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

/-- The two off-diagonal contributions cancel because the cycle
    exchanges the gains. The mixed coefficient is one. Hence
    R L(x) = L(S x) + (a-b)x on the whole plane. -/
theorem particle_closure_shift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (gap : IntrinsicSum Q b h a)
    (ph : PowerSpace Q e o K r H') (ri : Aligned Q e i) (rk : Aligned Q e k)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i e k o)
    (ii : IntrinsicSum Q i i I) (kk : IntrinsicSum Q k k N) :
    ∀ x y u v p q, S' x y → AreaOutput Q e o f H' x u →
      AreaOutput Q e o f H' y v → R' u p → am_mul Q e o h x q → IntrinsicSum Q v q p := by
  intro x y u v p q xy xu yv up hx
  obtain ⟨l,m,_,_,_,xl,xm,_⟩ := particle_tripod_point w x
  obtain ⟨L₁,L₂,_,_,_,yl,ym,_⟩ := particle_tripod_point w y
  have bl := fs x y l L₁ xy ((first x l).mpr xl) ((first y L₁).mpr yl)
  have am' := gs x y m L₂ xy ((second x m).mpr xm) ((second y L₂).mpr ym)
  obtain ⟨c,d,C,D,s,uc,ud,ic,nd,ld,mc,ds⟩ :=
    particle_area_coords w kc two three ph ri rk fit ii kk xl xm xu
  obtain ⟨j',k',C',D',t',vj,vk,ic',nd',ld',mc',kt⟩ :=
    particle_area_coords w kc two three ph ri rk fit ii kk yl ym yv
  obtain ⟨A,B,_,_,_,pa,pb,_⟩ := particle_tripod_point w p
  have ac := fr u p c A up ((first u c).mpr uc) ((first p A).mpr pa)
  have bd := gr u p d B up ((second u d).mpr ud) ((second p B).mpr pb)
  obtain ⟨_,al,_⟩ := am_total w (ad_axis w ac) l
  obtain ⟨_,bm,_⟩ := am_total w (ad_axis w bd) m
  obtain ⟨_,bs,_⟩ := am_total w (ad_axis w bd) s
  obtain ⟨_,hl,_⟩ := am_total w (ad_axis w hx) l
  obtain ⟨M₁,hm,_⟩ := am_total w (ad_axis w hx) m
  have law := an_group w
  have firstSum := defect_assoc w (an_swap w ld') (ad_right w law gap bl hl al)
    (an_swap w (ag_distrib w ld al (raq_cross w nd am' nd') ac))
  have bs' := ag_distrib w mc bm (raq_cross w ic bl ic') bs
  have st := defect_assoc w (an_swap w bs') (ad_right w law gap bm hm am') (an_swap w mc')
  obtain ⟨_,km⟩ := law.reversible.toProbeSum.total k' M₁
  have neg := defect_assoc w km (an_swap w st) kt
  have same := an_unique w (an_swap w neg)
    (an_swap w (ag_distrib w ds bd bs (am_zero_right w (ad_axis w bd))))
  have secondSum := (ag_rows w am_refl am_refl same).mp km
  obtain ⟨_,vq⟩ := law.reversible.toProbeSum.total v q
  have eq := frame_separates w (particle_primitive_basis w)
    (ap_add w vj (ap_linear w xl hx hl) vq firstSum) pa
    (ap_add w vk (ap_linear w xm hx hm) vq secondSum) pb
  exact (ag_rows w am_refl am_refl eq).mp vq

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureMove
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

/-- The unit product of the two frame gains fixes the entire area. -/
theorem particle_closure_area (w : rw_marked Q e o f M D₀ P)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (ab : am_mul Q e o a b e)
    (xu : R' x u) (yv : R' y v) (xy : wa Q e f o x y d) : wa Q e f o u v d := by
  obtain ⟨i,j,k,l,p,q,xi,xj,yk,yl,il,jk,dq⟩ := xy
  obtain ⟨A,ue,_⟩ := ap_total w u e
  obtain ⟨B,uf,_⟩ := ap_total w u f
  obtain ⟨C,ve,_⟩ := ap_total w v e
  obtain ⟨D,vf,_⟩ := ap_total w v f
  have ai := fr x u i A xu ((first x i).mpr xi) ((first u A).mpr ue)
  have bj := gr x u j B xu ((second x j).mpr xj) ((second u B).mpr uf)
  have ak := fr y v k C yv ((first y k).mpr yk) ((first v C).mpr ve)
  have bl := gr y v l D yv ((second y l).mpr yl) ((second v D).mpr vf)
  exact ⟨A,B,C,D,p,q,ue,uf,ve,vf,aq_quad w ab il ai bl am_one_left,
    aq_quad w (aq_comm w ab (ad_axis w bj)) jk bj ak am_one_left,dq⟩


/-- Moving the two inputs of the area equation moves the output
    by exactly the same motion. -/
theorem particle_closure_move (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R') (dk : TableAction K S')
    (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v d, R' x u → R' y v → wa Q e f o x y d → wa Q e f o u v d)
    (move : SectionMove R' I' H')
    (xu : R' x u) (yv : R' y v)
    (xy : AreaOutput Q e o f I' x y) : AreaOutput Q e o f H' u v := by
  intro t
  obtain ⟨s,ts⟩ := dk.total t
  have st := (inv s t).mpr ts
  obtain ⟨z,i,j,k,d,p,xs,xi,sj,zk,ys,id,pj⟩ := xy s
  obtain ⟨q,zq⟩ := ck.total z
  exact ⟨q,i,j,k,d,p,(hs_action_linear w kc lp ck).2.2.1 xu st zq xs,
    (move xu i).mp xi,(move st j).mp sj,(move zq k).mp zk,area y s v t d yv st ys,id,pj⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureGap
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

/-- Read the phase gap a second time. On opposite inputs its
    conjugate supplies the same product, so the next gap action
    is multiplication by the measured norm on the opposite input. -/
theorem particle_closure_gap (w : rw_marked Q e o f M D₀ P)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t)
    (xy : IntrinsicSum Q x y o) (hx : am_mul Q e o h x p)
    (ty : am_mul Q e o t y q) : am_mul Q e o h p q := by
  obtain ⟨c,hc,prod⟩ := norm
  have law := an_group w
  obtain ⟨_,sum⟩ := law.reversible.toProbeSum.total h c
  have line := (particle_factor_six w phases).2.1
  have zero := (residual_line w (ad_axis w phases.2.2) phases.2.1 gap hc sum).mpr line
  have neg := (ag_rows w am_refl am_refl zero).mp sum
  have rc := am_star_axis w (am_star_rev w hc)
  obtain ⟨_,cx,_⟩ := am_total w rc x
  obtain ⟨_,cy,_⟩ := am_total w rc y
  have cp := an_unique w (ag_distrib w xy cx cy (am_zero_right w rc))
    (an_swap w (ad_right w law neg hx cx am_zero_left))
  exact particle_reassociate w prod (am_move w cy am_refl am_refl cp) ty

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureProduct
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

/-- For the cyclically related maps U,V,W, the shift at Sx
    gives W x + R V x = h S x. The shift at R V x then gives
    U V x + h R V x = t R² x. The critical gap h converts
    the right sides into each other. -/
theorem particle_closure_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t)
    (ck : TableAction K R') (dk : TableAction K S')
    (inv : ∀ u v, R' u v ↔ S' v u)
    (back : ∀ u v z, R' u v → S' u z → IntrinsicSum Q v z u)
    (area : ∀ x y u v d, R' x u → R' y v → wa Q e f o x y d → wa Q e f o u v d)
    (rev : ∀ x y u v d, S' x u → S' y v → wa Q e f o x y d → wa Q e f o u v d)
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (ph : PowerSpace Q e o K r H')
    (shift : ∀ x y u v p q, S' x y → AreaOutput Q e o f H' x u →
      AreaOutput Q e o f H' y v → R' u p → am_mul Q e o h x q → IntrinsicSum Q v q p)
    (square : ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) :
    ∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
      AreaOutput Q e o f J' x u → am_mul Q e o h u p := by
  intro x y p u xy yp xu
  have inv' := fun i j => (inv j i).symm
  have jh : SectionMove S' J' H' := fun {_ _} vu d => (hj ((inv _ _).mpr vu) d).symm
  have ij : SectionMove S' I' J' := fun {_ _} vu d => (ji ((inv _ _).mpr vu) d).symm
  obtain ⟨d,xd⟩ := dk.total x
  obtain ⟨i,di⟩ := dk.total d
  obtain ⟨q,yq⟩ := dk.total y
  obtain ⟨j,qj⟩ := dk.total q
  obtain ⟨v,uv⟩ := dk.total u
  obtain ⟨Y,yY⟩ := ck.total y
  obtain ⟨A,xA⟩ := ck.total x
  obtain ⟨B,aB⟩ := ck.total A
  have neg₁ := particle_factor_three w (R':=S')
    (fun i j l ij' jl => back j i l ((inv j i).mpr ij') jl) ((inv y Y).mp yY) yq qj
  have neg₂ := particle_factor_three w (R':=R')
    (fun i j l ij' jl => an_swap w (back j l i jl ((inv i j).mp ij'))) ((inv d x).mpr xd) xA aB
  have rh := az_diff_axis w phases.1 (ad_axis w phases.2.2) gap
  obtain ⟨D,hd,_⟩ := am_total w rh d
  have add := shift d i v j u D di (particle_closure_move w kc lp dk ck inv' rev jh xd uv xu)
    (particle_closure_move w kc lp dk ck inv' rev jh di qj
      (particle_closure_move w kc lp dk ck inv' rev ij xd yq xy))
    ((inv v u).mpr uv) hd
  have uY := ro_back w (an_swap w add) (an_swap w neg₁)
  obtain ⟨s,Ys,_⟩ := particle_area_total w kc two three ph Y
  obtain ⟨Z,sZ⟩ := ck.total s
  have tb := (hs_action_linear w kc lp ck).2.2.2 aB sZ (square A Y s (particle_closure_move w kc lp ck dk inv area ih xA yY xy) Ys)
  have hD := particle_closure_gap w phases gap norm neg₂ hd tb
  obtain ⟨M₁,hY,_⟩ := am_total w rh Y
  obtain ⟨_,hu,_⟩ := am_total w rh u
  have pY := shift Y y s p Z M₁ ((inv y Y).mp yY) Ys yp sZ hY
  have eq := (an_group w).cancel (an_swap w (ag_distrib w uY hu hY hD)) (an_swap w pY) am_refl
  exact am_move w hu am_refl am_refl eq

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureRotate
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

/-- Conjugation by the complementary motion carries both the
    square law and the ordered product to the next starting point. -/
theorem particle_closure_rotate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R') (dk : TableAction K S')
    (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v d, R' x u → R' y v → wa Q e f o x y d → wa Q e f o u v d)
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (square : ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s)
    (product : ∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
      AreaOutput Q e o f J' x u → am_mul Q e o h u p) :
    (∀ a u s, AreaOutput Q e o f I' a u → AreaOutput Q e o f I' u s → am_mul Q e o t a s) ∧
    ∀ x y p u, AreaOutput Q e o f J' x y → AreaOutput Q e o f I' y p →
      AreaOutput Q e o f H' x u → am_mul Q e o h u p := by
  obtain ⟨_,_,_,scalar⟩ := hs_action_linear w kc lp dk
  constructor
  · intro a u s au us
    obtain ⟨b,ab⟩ := ck.total a
    obtain ⟨v,uv⟩ := ck.total u
    obtain ⟨l,sl⟩ := ck.total s
    have bv := particle_closure_move w kc lp ck dk inv area ih ab uv au
    have vl := particle_closure_move w kc lp ck dk inv area ih uv sl us
    exact scalar ((inv a b).mp ab) ((inv s l).mp sl) (square b v l bv vl)
  intro x y p u xy yp xu
  obtain ⟨A,xa⟩ := ck.total x
  obtain ⟨B,yb⟩ := ck.total y
  obtain ⟨C,pc⟩ := ck.total p
  obtain ⟨D,ud⟩ := ck.total u
  have ab := particle_closure_move w kc lp ck dk inv area ji xa yb xy
  have bc := particle_closure_move w kc lp ck dk inv area ih yb pc yp
  have ad := particle_closure_move w kc lp ck dk inv area hj xa ud xu
  exact scalar ((inv u D).mp ud) ((inv p C).mp pc) (product A B C D ab bc ad)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureRecover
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

/-- At the repeated input, the area recovers twice the value of
    the quadratic. This also applies when the output is zero. -/
theorem particle_closure_diagonal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (xu : AreaOutput Q e o f H' x u)
    (xa : H' x a) : ∃ b, am_mul Q e o r a b ∧ wa Q e f o u x b := by
  have law := an_group w
  have rr := an_sum_axis w am_unit am_unit two
  obtain ⟨z,i,j,c,d,p,xx,xi,xj,zc,ux,id,pj⟩ := xu x
  have eq := particle_section_single w kc two three ph.1 xi xa
  have eq' := particle_section_single w kc two three ph.1 xj xa
  obtain ⟨n,rr',_⟩ := am_total w rr r
  have pow := (rpow_step w (rpow_one w rr) two).mpr rr'
  obtain ⟨_,na,zn⟩ := particle_power_gain w ph.2 pow x z a ((ri_double w two).mpr xx) xa
  obtain ⟨b,ra,_⟩ := am_total w rr a
  have nc := particle_section_single w kc two three ph.1 zn zc
  have rbc := particle_reassociate w rr' ra (am_move w na am_refl am_refl nc)
  have aa := (ri_double w two).mp ra
  have bb := (ri_double w two).mp rbc
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have ad := (ag_rows w eq am_refl am_refl).mp id
  have pa := (ag_rows w am_refl eq' am_refl).mp pj
  have bd := raq_medial w ad (zero a).2 aa (zero d).2 pa
  exact ⟨b,ra,wa_compat w ux am_refl am_refl (law.cancel bd bb am_refl)⟩


/-- The product reading, if represented by a quadratic, determines
    its entire graph. -/
theorem particle_closure_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pd : PowerSpace Q e o K r D') (pj : PowerSpace Q e o K r J')
    (left : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f D' x p)
    (right : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f J' x p) :
    Equivalent D' J' := by
  apply particle_tripod_equal w kc two three pd pj
  intro x
  obtain ⟨u,xu,_⟩ := particle_area_total w kc two three pi x
  obtain ⟨p,up,_⟩ := particle_area_total w kc two three ph u
  obtain ⟨a,da⟩ := (particle_span w kc two three pd.1 x).1
  obtain ⟨b,jb⟩ := (particle_span w kc two three pj.1 x).1
  obtain ⟨_,ra,px⟩ := particle_closure_diagonal w kc two three pd (left x u p xu up) da
  obtain ⟨_,rb,px'⟩ := particle_closure_diagonal w kc two three pj (right x u p xu up) jb
  have ba := (am_cancel w (ri_two_live w two) rb ra).mpr (wa_unique w px' px)
  exact ⟨a,da,particle_section_rows w kc pj.1 jb ba⟩


/-- Scaling the section scales the output, with the same scalar
    in both places. -/
theorem particle_closure_scale (w : rw_marked Q e o f M D₀ P)
    (xu : AreaOutput Q e o f J' x u) (hu : am_mul Q e o h u p) :
    AreaOutput Q e o f (SectionScale Q e o h J') x p := by
  intro y
  obtain ⟨z,a,b,c,d,l,xy,xa,yb,zc,uy,ad,lb⟩ := xu y
  have rh := ad_axis w hu
  obtain ⟨A,ha,_⟩ := am_total w rh a
  obtain ⟨B,hb,_⟩ := am_total w rh b
  obtain ⟨C,hc,_⟩ := am_total w rh c
  obtain ⟨D,hd,_⟩ := am_total w rh d
  obtain ⟨_,hl,_⟩ := am_total w rh l
  exact ⟨z,A,B,C,D,_,xy,⟨a,xa,ha⟩,⟨b,yb,hb⟩,⟨c,zc,hc⟩,
    wa_scale w uy hu hd,ag_distrib w ad ha hd hl,ag_distrib w lb hl hb hc⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureSymmetry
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

/-- Exchange the two inputs in the polarized reading of a quadratic.
    The area stays the same because the two section values simply
    exchange places in the sum. -/
theorem particle_closure_polar (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H')
    (xu : AreaOutput Q e o f H' x u) (yv : AreaOutput Q e o f H' y v)
    (ud : wa Q e f o u y d) : wa Q e f o v x d := by
  have law := an_group w
  obtain ⟨z,a,b,c,h,p,xy,xa,yb,zc,uy,ah,pb⟩ := xu y
  obtain ⟨Z,B,A,C,D,E,yx,yB,xA,zC,vx,bD,ea⟩ := yv x
  have ac := particle_section_single w kc two three ph.1 xA xa
  have bc := particle_section_single w kc two three ph.1 yB yb
  have cc := particle_section_single w kc two three ph.1 zC
    (particle_partner_input w kc ph.1 zc (law.single xy (an_swap w yx)))
  obtain ⟨s,bh⟩ := law.reversible.toProbeSum.total b h
  have sa := defect_assoc w bh (an_swap w ah) (an_swap w pb)
  have es := law.cancel (an_swap w ((ag_rows w am_refl ac cc).mp ea)) (an_swap w sa) am_refl
  have dh := law.cancel ((ag_rows w bc am_refl es).mp bD) bh am_refl
  exact wa_compat w vx am_refl am_refl (am_trans dh (wa_unique w uy ud))


/-- Whenever one order of composition is itself the area map of a
    quadratic, exchanging the order negates the output everywhere.
    No orbit, normalization, or particular product section is prescribed. -/
theorem particle_closure_symmetry (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (compose : ∀ a u p, AreaOutput Q e o f I' a u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f J' a p) :
    ∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o := by
  intro a u v p q au av up vq
  have law := an_group w
  obtain ⟨s,pq⟩ := law.reversible.toProbeSum.total p q
  have blank : ∀ y, wa Q e f o s y o := by
    intro y
    obtain ⟨k,yk,_⟩ := particle_area_total w kc two three pi y
    obtain ⟨z,kz,_⟩ := particle_area_total w kc two three ph k
    obtain ⟨d,py⟩ := wa_total w p y
    obtain ⟨_,dn,_⟩ := law.inverse d
    have ku := particle_closure_polar w kc two three pi up yk py
    have za := particle_closure_polar w kc two three ph au kz (wa_flip w ku dn)
    have qy := particle_closure_polar w kc two three pj (compose y k z yk kz) (compose a v q av vq) za
    exact wa_add w py qy pq dn
  have oo := (law.reversible.toProbeSum.zero (ra_origin w) o).1
  have so := frame_separates w (particle_primitive_basis w) (wa_read w (blank f)) (ap_zero w e)
    (wa_other w (wa_flip w (blank e) oo)) (ap_zero w f)
  exact (ag_rows w am_refl am_refl so).mp pq

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureTable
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

/-- Return a product to the quadratic section space. Every possible
    representative has the same graph, and its measured mean reads
    the product multiplier. The opposite order follows by symmetry. -/
theorem particle_closure_table (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ u v z, R' u v → S' u z → IntrinsicSum Q v z u)
    (xy : R' x y) (xz : S' x z)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (rh : Aligned Q e h) (unit : CyclicMean Q e o t x y z J' e)
    (square : ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s)
    (product : ∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
      AreaOutput Q e o f J' x u → am_mul Q e o h u p) :
    (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
    (∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
      AreaOutput Q e o f J' x u → am_mul Q e o h u p) ∧
    (∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) ∧
    PowerSpace Q e o K r (SectionScale Q e o h J') ∧
    ∀ D', PowerSpace Q e o K r D' →
      ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ↔
        Equivalent D' (SectionScale Q e o h J')) ∧
      ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) →
        ∀ c, CyclicMean Q e o t x y z D' c ↔ SameRow Q c h) := by
  have ps := (particle_power_space w kc lp r).2.1.1 h J' rh pj
  have realize : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f (SectionScale Q e o h J') x p := by
    intro a u p au up
    obtain ⟨v,av,_⟩ := particle_area_total w kc two three pj a
    exact particle_closure_scale w av (product a u p v au up av)
  refine ⟨square,product,particle_closure_symmetry w kc two three ph pi ps realize,ps,?_⟩
  intro D' pd
  have unique := fun test => particle_closure_unique w kc two three ph pi pd ps test realize
  refine ⟨⟨unique,?_⟩,?_⟩
  · intro eq a u p au up b
    obtain ⟨c,i,j,k,d,l,ac,ai,bj,ck',pb,id,lj⟩ := realize a u p au up b
    exact ⟨c,i,j,k,d,l,ac,(eq a i).mpr ai,(eq b j).mpr bj,(eq c k).mpr ck',pb,id,lj⟩
  intro test c
  have eq := unique test
  have cycle := particle_cyclic_mean w kc lp two three neg ck dk back xy xz
  obtain ⟨i,j,k,m,n,xi,yj,zk,jk,im,th⟩ := cycle.2.2.2.1 J' e h h unit (am_one_right w rh)
  have hit : CyclicMean Q e o t x y z D' h :=
    ⟨i,j,k,m,n,(eq x i).mpr xi,(eq y j).mpr yj,(eq z k).mpr zk,jk,im,th⟩
  obtain ⟨v,_,read⟩ := cycle.1 D' pd
  have hv := (read h).mp hit
  exact ⟨fun value => am_trans ((read c).mp value) (am_rev hv),
    fun ch => (read c).mpr (am_trans ch hv)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureOrbit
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

/-- The ordered law and the measured multiplier persist all the
    way around the orbit. No symmetry exchanging the frame is
    needed for this step once the square is known. -/
theorem particle_closure_orbit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ u v z, R' u v → S' u z → IntrinsicSum Q v z u)
    (xy : R' x y) (xz : S' x z)
    (inv : ∀ u v, R' u v ↔ S' v u)
    (phases : SixthPair Q e o a b)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (gap : IntrinsicSum Q b h a) (norm : NormAt Q e o h t)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (unit : CyclicMean Q e o t x y z H' e)
    (ri : Aligned Q e i) (rk : Aligned Q e k)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i e k o)
    (square : ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) :
    let law := fun (H' I' J' : X → X → Prop) =>
      (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
        (∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
          AreaOutput Q e o f J' x u → am_mul Q e o h u p) ∧
        (∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
          AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) ∧
        PowerSpace Q e o K r (SectionScale Q e o h J') ∧
        ∀ D', PowerSpace Q e o K r D' →
          ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
            AreaOutput Q e o f D' x p) ↔
            Equivalent D' (SectionScale Q e o h J')) ∧
          ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
            AreaOutput Q e o f D' x p) →
            ∀ c, CyclicMean Q e o t x y z D' c ↔ SameRow Q c h)
    law H' I' J' ∧ law I' J' H' ∧ law J' H' I' := by
  intro law
  have area : ∀ x y u v d, R' x u → R' y v → wa Q e f o x y d → wa Q e f o u v d :=
    fun _ _ _ _ _ => particle_closure_area w first second fr gr phases.2.2
  have rev : ∀ x y u v d, S' x u → S' y v → wa Q e f o x y d → wa Q e f o u v d :=
    fun _ _ _ _ _ => particle_closure_area w first second fs gs (am_reverse w phases.2.2)
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,ii⟩ := sum i i
  obtain ⟨_,kk⟩ := sum k k
  have shift := particle_closure_shift w kc two three first second fr gr fs gs gap ph ri rk fit ii kk
  have uv := particle_closure_product w kc lp two three phases gap norm ck dk inv back area rev ih ji hj
    ph shift square
  obtain ⟨vv,vw⟩ := particle_closure_rotate w kc lp ck dk inv area ih ji hj square uv
  obtain ⟨ww,wu⟩ := particle_closure_rotate w kc lp ck dk inv area ji hj ih vv vw
  have rh := az_diff_axis w phases.1 (ad_axis w phases.2.2) gap
  have cycle := (particle_cyclic_mean w kc lp two three neg ck dk back xy xz).2.1
  have mi := (cycle I' H' ph ih e).mpr unit
  have mj := (cycle J' I' pi ji e).mpr mi
  exact ⟨particle_closure_table w kc lp two three neg ck dk back xy xz ph pi pj rh mj square uv,
    particle_closure_table w kc lp two three neg ck dk back xy xz pi pj ph rh unit vv vw,
    particle_closure_table w kc lp two three neg ck dk back xy xz pj ph pi rh mi ww wu⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureScalar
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

/-- Scalar covariance in the input follows by exchanging the two
    arguments in the polarization, then scaling the area. -/
theorem particle_closure_scalar (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (xu : AreaOutput Q e o f H' x u)
    (yv : AreaOutput Q e o f H' y v) (dx : am_mul Q e o d x y) :
    am_mul Q e o d u v := by
  have rd := ad_axis w dx
  obtain ⟨l,du,_⟩ := am_total w rd u
  have read : ∀ b, ∃ c, wa Q e f o l b c ∧ wa Q e f o v b c := by
    intro b
    obtain ⟨p,bp,_⟩ := particle_area_total w kc two three ph b
    obtain ⟨a,ub⟩ := wa_total w u b
    obtain ⟨c,da,_⟩ := am_total w rd a
    have px := particle_closure_polar w kc two three ph xu bp ub
    exact ⟨c,wa_scale w ub du da,
      particle_closure_polar w kc two three ph bp yv (area_scale_right w px dx da)⟩
  obtain ⟨_,lf,vf⟩ := read f
  obtain ⟨b,le,ve⟩ := read e
  obtain ⟨_,neg,_⟩ := (an_group w).inverse b
  exact am_move w du am_refl am_refl (frame_separates w (particle_primitive_basis w)
    (wa_read w lf) (wa_read w vf) (wa_other w (wa_flip w le neg)) (wa_other w (wa_flip w ve neg)))


/-- Doubling the number of factors in the product makes the
    common scalar act twice. -/
theorem particle_closure_twice (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (rd : Aligned Q e d)
    (xu : AreaOutput Q e o f I' x u) (up : AreaOutput Q e o f H' u p)
    (xv : AreaOutput Q e o f (SectionScale Q e o d I') x v)
    (vq : AreaOutput Q e o f (SectionScale Q e o d H') v q) :
    ∃ l, am_mul Q e o d p l ∧ am_mul Q e o d l q := by
  have scale := (particle_power_space w kc lp r).2.1.1
  obtain ⟨_,du,_⟩ := am_total w rd u
  have uv := particle_area_unique w kc two three (scale d I' rd pi) (particle_closure_scale w xu du) xv
  obtain ⟨l,vl,_⟩ := particle_area_total w kc two three ph v
  have dp := particle_closure_scalar w kc two three ph up vl (am_move w du am_refl am_refl uv)
  obtain ⟨_,dl,_⟩ := am_total w rd l
  have lq := particle_area_unique w kc two three (scale d H' rd ph) (particle_closure_scale w vl dl) vq
  exact ⟨l,dp,am_move w dl am_refl am_refl lq⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureExact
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

/-- Requiring the scaled product to reproduce the third map
    determines the common live scale, even for one cyclic order.
    Test on the image of the unit under the third map so its next
    output is the nonzero scalar three. -/
theorem particle_closure_exact (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (square : ∀ a u s, AreaOutput Q e o f J' a u → AreaOutput Q e o f J' u s → am_mul Q e o t a s)
    (product : ∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
      AreaOutput Q e o f J' x u → am_mul Q e o h u p)
    (rd : Aligned Q e d) (nd : ¬ SameRow Q d o) :
    (∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
      AreaOutput Q e o f (SectionScale Q e o d J') x p) ↔ am_mul Q e o d h e := by
  have scale := (particle_power_space w kc lp r).2.1.1
  constructor
  · intro returned
    obtain ⟨x,ex,_⟩ := particle_area_total w kc two three pj e
    obtain ⟨b,xb,_⟩ := particle_area_total w kc two three pj x
    have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
    have bt := am_congr w (square e x b ex xb) (am_one_right w rt) am_refl am_refl
    have rb := am_along rt (am_rev bt)
    have nb : ¬ SameRow Q b o := fun bo =>
      roc_live w (rc_succ (count_one w) two) three (am_trans (am_rev bt) bo)
    obtain ⟨u,xu,_⟩ := particle_area_total w kc two three pi x
    obtain ⟨p,up,_⟩ := particle_area_total w kc two three ph u
    obtain ⟨v,xv,_⟩ := particle_area_total w kc two three (scale d I' rd pi) x
    obtain ⟨q,vq,_⟩ := particle_area_total w kc two three (scale d H' rd ph) v
    obtain ⟨l,dp,dl⟩ := particle_closure_twice w kc lp two three ph pi rd xu up xv vq
    obtain ⟨_,db,_⟩ := am_total w rd b
    have eq := particle_area_unique w kc two three (scale d J' rd pj)
      (returned x v q xv vq) (particle_closure_scale w xb db)
    have lb := (am_cancel w nd dl db).mpr eq
    obtain ⟨_,dh,_⟩ := am_total w rd h
    have prod := am_compose w dh (product x u p b xu up xb) dp
    have one := (am_cancel w nb (aq_comm w prod rb) (am_one_right w rb)).mpr lb
    exact am_move w dh am_refl am_refl one
  intro dh x v q xv vq
  obtain ⟨u,xu,_⟩ := particle_area_total w kc two three pi x
  obtain ⟨p,up,_⟩ := particle_area_total w kc two three ph u
  obtain ⟨b,xb,_⟩ := particle_area_total w kc two three pj x
  obtain ⟨_,dp,dl⟩ := particle_closure_twice w kc lp two three ph pi rd xu up xv vq
  have back := particle_reassociate w dh (product x u p b xu up xb) am_one_left
  exact particle_closure_scale w xb (am_move w dl am_refl (am_congr w dp back am_refl am_refl) am_refl)


/-- On the scale recovered by exact composition the square reverses
    each input. No sign is specified in the scale comparison. -/
theorem particle_closure_turn (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t)
    (ph : PowerSpace Q e o K r H')
    (square : ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s)
    (dh : am_mul Q e o d h e) :
    ∀ a u s, AreaOutput Q e o f (SectionScale Q e o d H') a u → AreaOutput Q e o f (SectionScale Q e o d H') u s → IntrinsicSum Q a s o := by
  intro x v q xv vq
  obtain ⟨u,xu,_⟩ := particle_area_total w kc two three ph x
  obtain ⟨p,up,_⟩ := particle_area_total w kc two three ph u
  obtain ⟨l,dp,dl⟩ := particle_closure_twice w kc lp two three ph ph (ad_axis w dh) xu up xv vq
  obtain ⟨b,xb,bx⟩ := (an_group w).inverse x
  obtain ⟨_,hb,_⟩ := am_total w (ad_axis w (am_reverse w dh)) b
  have hp := particle_closure_gap w phases gap norm bx hb (square x u p xu up)
  have same := am_congr w dp (particle_reassociate w dh hp am_one_left) am_refl am_refl
  have qb := am_congr w dl (particle_reassociate w dh hb am_one_left) am_refl same
  exact (ag_rows w am_refl (am_rev qb) am_refl).mp xb

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureNormalize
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

/-- Four evaluations return the original row. Two evaluations
    return that row only at zero. -/
theorem particle_closure_four (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t)
    (ph : PowerSpace Q e o K r H')
    (square : ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s)
    (dh : am_mul Q e o d h e) :
    PowerSpace Q e o K r (SectionScale Q e o d H') ∧
      (∀ a u s, AreaOutput Q e o f (SectionScale Q e o d H') a u → AreaOutput Q e o f (SectionScale Q e o d H') u s → IntrinsicSum Q a s o) ∧
      ∀ x y z u v, AreaOutput Q e o f (SectionScale Q e o d H') x y →
        AreaOutput Q e o f (SectionScale Q e o d H') y z →
        AreaOutput Q e o f (SectionScale Q e o d H') z u →
        AreaOutput Q e o f (SectionScale Q e o d H') u v →
        SameRow Q v x ∧ (SameRow Q z x ↔ SameRow Q x o) := by
  have turn := particle_closure_turn w kc lp two three phases gap norm ph square dh
  refine ⟨(particle_power_space w kc lp r).2.1.1 d H' (ad_axis w dh) ph,turn,?_⟩
  intro x y z u v xy yz zu uv
  have xz := turn x y z xy yz
  have zv := turn z u v zu uv
  exact ⟨an_unique w zv (an_swap w xz),
    ⟨fun zx => (an_fixed w xz).mp (am_rev zx),fun xo => am_rev ((an_fixed w xz).mpr xo)⟩⟩


/-- Simultaneous reproduction in all three orders determines one
    common normalization. Each cyclic pair separately recovers it. -/
theorem particle_closure_normalize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (uu : ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) (vv : ∀ a u s, AreaOutput Q e o f I' a u → AreaOutput Q e o f I' u s → am_mul Q e o t a s)
    (ww : ∀ a u s, AreaOutput Q e o f J' a u → AreaOutput Q e o f J' u s → am_mul Q e o t a s)
    (uv : ∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
      AreaOutput Q e o f J' x u → am_mul Q e o h u p)
    (vw : ∀ x y p u, AreaOutput Q e o f J' x y → AreaOutput Q e o f I' y p →
      AreaOutput Q e o f H' x u → am_mul Q e o h u p)
    (wu : ∀ x y p u, AreaOutput Q e o f H' x y → AreaOutput Q e o f J' y p →
      AreaOutput Q e o f I' x u → am_mul Q e o h u p) :
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    let turn := fun (d : X) (H' : X → X → Prop) =>
      PowerSpace Q e o K r (SectionScale Q e o d H') ∧
        (∀ a u s, AreaOutput Q e o f (SectionScale Q e o d H') a u → AreaOutput Q e o f (SectionScale Q e o d H') u s → IntrinsicSum Q a s o) ∧
        ∀ x y z u v, AreaOutput Q e o f (SectionScale Q e o d H') x y →
          AreaOutput Q e o f (SectionScale Q e o d H') y z →
          AreaOutput Q e o f (SectionScale Q e o d H') z u →
          AreaOutput Q e o f (SectionScale Q e o d H') u v →
          SameRow Q v x ∧ (SameRow Q z x ↔ SameRow Q x o)
    ∃ d, Aligned Q e d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d h e ∧
      turn d H' ∧ turn d I' ∧ turn d J' ∧
      returns d H' I' J' ∧ returns d I' J' H' ∧ returns d J' H' I' ∧
      ∀ c, Aligned Q e c → ¬ SameRow Q c o →
        (returns c H' I' J' ↔ SameRow Q c d) ∧
        (returns c I' J' H' ↔ SameRow Q c d) ∧ (returns c J' H' I' ↔ SameRow Q c d) := by
  intro returns turn
  have rh := az_diff_axis w phases.1 (ad_axis w phases.2.2) gap
  have nh : ¬ SameRow Q h o := by
    obtain ⟨_,_,hc⟩ := norm
    exact fun ho => roc_live w (rc_succ (count_one w) two) three ((am_zero w hc).mpr (.inl ho))
  obtain ⟨d,rd,nd,_,hd,dh,_⟩ := am_inverse w rh nh
  refine ⟨d,rd,nd,dh,
    particle_closure_four w kc lp two three phases gap norm ph uu dh,
    particle_closure_four w kc lp two three phases gap norm pi vv dh,
    particle_closure_four w kc lp two three phases gap norm pj ww dh,
    (particle_closure_exact w kc lp two three ph pi pj ww uv rd nd).mpr dh,
    (particle_closure_exact w kc lp two three pi pj ph uu vw rd nd).mpr dh,
    (particle_closure_exact w kc lp two three pj ph pi vv wu rd nd).mpr dh,?_⟩
  intro c rc nc
  have unique : am_mul Q e o c h e ↔ SameRow Q c d :=
    ⟨fun ch => (am_cancel w nh (am_reverse w ch) hd).mpr am_refl,
      fun cd => am_move w dh (am_rev cd) am_refl am_refl⟩
  exact ⟨Iff.trans (particle_closure_exact w kc lp two three ph pi pj ww uv rc nc) unique,
    Iff.trans (particle_closure_exact w kc lp two three pi pj ph uu vw rc nc) unique,
    Iff.trans (particle_closure_exact w kc lp two three pj ph pi vv wu rc nc) unique⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureSelect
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

/-- No representative or scalar is supplied to the closure test.
    If a product is an area map at all, polarization forces
    cancellation. In the converse direction, derive the entire
    multiplication table before identifying the representative. -/
theorem particle_closure_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ u v z, R' u v → S' u z → IntrinsicSum Q v z u)
    (xy : R' x y) (xz : S' x z)
    (inv : ∀ u v, R' u v ↔ S' v u)
    (phases : SixthPair Q e o a b)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (gap : IntrinsicSum Q b h a) (norm : NormAt Q e o h t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ef : T' e f)
    (test : ∀ H' I', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      SectionMove T' H' H' → PowerSpace Q e o K r I' → SectionMove R' I' H' →
      (CyclicAxis Q e o r t K x y z R' T' H' ↔
        ∃ u v p q, AreaOutput Q e o f H' e u ∧ AreaOutput Q e o f I' e v ∧
          AreaOutput Q e o f I' u p ∧ AreaOutput Q e o f H' v q ∧ IntrinsicSum Q p q o) ∧
      (CyclicAxis Q e o r t K x y z R' T' H' →
        ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s)) :
    let law := fun (H' I' J' : X → X → Prop) =>
      (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
        (∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
          AreaOutput Q e o f J' x u → am_mul Q e o h u p) ∧
        (∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
          AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) ∧
        PowerSpace Q e o K r (SectionScale Q e o h J') ∧
        ∀ D', PowerSpace Q e o K r D' →
          ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
            AreaOutput Q e o f D' x p) ↔
            Equivalent D' (SectionScale Q e o h J')) ∧
          ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
            AreaOutput Q e o f D' x p) →
            ∀ c, CyclicMean Q e o t x y z D' c ↔ SameRow Q c h)
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    let turn := fun (d : X) (H' : X → X → Prop) =>
      PowerSpace Q e o K r (SectionScale Q e o d H') ∧
        (∀ a u s, AreaOutput Q e o f (SectionScale Q e o d H') a u → AreaOutput Q e o f (SectionScale Q e o d H') u s → IntrinsicSum Q a s o) ∧
        ∀ x y z u v, AreaOutput Q e o f (SectionScale Q e o d H') x y →
          AreaOutput Q e o f (SectionScale Q e o d H') y z →
          AreaOutput Q e o f (SectionScale Q e o d H') z u →
          AreaOutput Q e o f (SectionScale Q e o d H') u v →
          SameRow Q v x ∧ (SameRow Q z x ↔ SameRow Q x o)
    ∀ H' I' J', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      SectionMove T' H' H' → PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
      SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
      (CyclicAxis Q e o r t K x y z R' T' H' ↔
        ∃ D', PowerSpace Q e o K r D' ∧
          ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
            AreaOutput Q e o f D' x p) ∧
      (CyclicAxis Q e o r t K x y z R' T' H' →
        law H' I' J' ∧ law I' J' H' ∧ law J' H' I' ∧
        ∃ d, Aligned Q e d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d h e ∧
          turn d H' ∧ turn d I' ∧ turn d J' ∧
          returns d H' I' J' ∧ returns d I' J' H' ∧ returns d J' H' I' ∧
          ∀ c, Aligned Q e c → ¬ SameRow Q c o →
            (returns c H' I' J' ↔ SameRow Q c d) ∧
            (returns c I' J' H' ↔ SameRow Q c d) ∧ (returns c J' H' I' ↔ SameRow Q c d)) := by
  intro law returns turn H' I' J' ph unit fixed pi pj ih ji hj
  have base := test H' I' ph unit fixed pi ih
  have complete : CyclicAxis Q e o r t K x y z R' T' H' →
      law H' I' J' ∧ law I' J' H' ∧ law J' H' I' := by
    intro axis
    obtain ⟨c,rc,fit⟩ := particle_tripod_form w kc two three mixed ef ph unit fixed
    exact particle_closure_orbit w kc lp two three neg ck dk back xy xz inv phases first second fr gr fs gs gap norm
      ph pi pj ih ji hj unit rc rc fit (base.2 axis)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro axis
    have found := (complete axis).1.2.2.2
    have ps := found.1
    exact ⟨SectionScale Q e o h J',ps,((found.2 _ ps).1).mpr (fun _ _ => Iff.rfl)⟩
  · rintro ⟨D',pd,compose⟩
    have cancel := particle_closure_symmetry w kc two three ph pi pd compose
    obtain ⟨u,eu,_⟩ := particle_area_total w kc two three ph e
    obtain ⟨v,ev,_⟩ := particle_area_total w kc two three pi e
    obtain ⟨p,up,_⟩ := particle_area_total w kc two three pi u
    obtain ⟨q,vq,_⟩ := particle_area_total w kc two three ph v
    exact base.1.mpr ⟨u,v,p,q,eu,ev,up,vq,cancel e u v p q eu ev up vq⟩
  intro axis
  obtain ⟨uv,vw,wu⟩ := complete axis
  exact ⟨uv,vw,wu,particle_closure_normalize w kc lp two three phases gap norm ph pi pj
    uv.1 vw.1 wu.1 uv.2.1 vw.2.1 wu.2.1⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureFrame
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

/-- Use the same frame for the three products, the two readings and the critical gap. -/
theorem particle_closure_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (phaseGap : IntrinsicSum Q b Z a) (norm : NormAt Q e o Z t) (tp : am_mul Q e o t p r) (tl : am_mul Q e o t l g)
    (rl : Aligned Q e l) (gap : IntrinsicSum Q e l p)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (td : am_mul Q e o t d e) (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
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
      let exchange := fun T' : X → X → Prop =>
        TableAction K T' ∧ TableAction L T' ∧ T' e f ∧ T' f e ∧
        ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)
      (∃ T', exchange T') ∧ ∀ T', exchange T' →
        ((∀ H' a, PowerSpace Q e o K r H' → ∃ p, AreaOutput Q e o f H' a p ∧
            ∀ q, AreaOutput Q e o f H' a q → SameRow Q q p) ∧
          (∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
              ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
                SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J') ∧
          (let law := fun (H' I' J' : X → X → Prop) =>
               (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
                 (∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
                   AreaOutput Q e o f J' x u → am_mul Q e o Z u p) ∧
                 (∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
                   AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) ∧
                 PowerSpace Q e o K r (SectionScale Q e o Z J') ∧
                 ∀ D', PowerSpace Q e o K r D' →
                   ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                     AreaOutput Q e o f D' x p) ↔
                     Equivalent D' (SectionScale Q e o Z J')) ∧
                   ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                     AreaOutput Q e o f D' x p) →
                     ∀ c, CyclicMean Q e o t x y z D' c ↔ SameRow Q c Z)
           let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
             ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
               AreaOutput Q e o f (SectionScale Q e o d J') x p
           let turn := fun (d : X) (H' : X → X → Prop) =>
             PowerSpace Q e o K r (SectionScale Q e o d H') ∧
               (∀ a u s, AreaOutput Q e o f (SectionScale Q e o d H') a u → AreaOutput Q e o f (SectionScale Q e o d H') u s → IntrinsicSum Q a s o) ∧
               ∀ x y z u v, AreaOutput Q e o f (SectionScale Q e o d H') x y →
                 AreaOutput Q e o f (SectionScale Q e o d H') y z →
                 AreaOutput Q e o f (SectionScale Q e o d H') z u →
                 AreaOutput Q e o f (SectionScale Q e o d H') u v →
                 SameRow Q v x ∧ (SameRow Q z x ↔ SameRow Q x o)
           ∀ H' I' J', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
             SectionMove T' H' H' → PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
             SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
             (CyclicAxis Q e o r t K x y z R' T' H' ↔
               ∃ D', PowerSpace Q e o K r D' ∧
                 ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                   AreaOutput Q e o f D' x p) ∧
             (CyclicAxis Q e o r t K x y z R' T' H' →
               law H' I' J' ∧ law I' J' H' ∧ law J' H' I' ∧
               ∃ d, Aligned Q e d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d Z e ∧
                 turn d H' ∧ turn d I' ∧ turn d J' ∧
                 returns d H' I' J' ∧ returns d I' J' H' ∧ returns d J' H' I' ∧
                 ∀ c, Aligned Q e c → ¬ SameRow Q c o →
                   (returns c H' I' J' ↔ SameRow Q c d) ∧
                   (returns c I' J' H' ↔ SameRow Q c d) ∧ (returns c J' H' I' ↔ SameRow Q c d)))) ∧
        (∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
          ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
          CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
          PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
          PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
          U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
          (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') ∧
          ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
            (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
              FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V')) ∧
        (∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
        (∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
          PartnerRead Q e o Z' H' (SectionScale Q e o g H')) ∧
        ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
          SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
          Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t B') ∧
          (∃ V', SplitMotion Q K I' V') ∧ (∃ W', SplitMotion Q K J' W') ∧
          (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
            (∀ x, SectionAdd Q (SectionScale Q e o a H')
              (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
            SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) ∧
          ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
          ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
          ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
          ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
            ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
            ColumnPair Q e o K r J' J' l) := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,apart,ex,all⟩ :=
    particle_area_frame w kc lp two three four neg opp ph tp tl rl gap roots td aa bb mn mm nn prod me ne diff
  have cycle := particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz
  have mixed := particle_cyclic_mixed w two three neg mn row left right cycle.1
  have unique := particle_cyclic_unique w kc two three neg mn mm nn prod td row left right
  have bx := particle_line_unit_product w kc two three pb.1 fg hf.2.2 hg.2.2
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,apart,ex,?_⟩
  intro T' exchange
  have old := all T' exchange
  refine ⟨⟨old.1.1,?_,?_⟩,old.2⟩
  · intro H' ph' unit
    obtain ⟨I',pi,ih⟩ := old.1.2.1 H' ph'
    obtain ⟨J',pj,ji,hj,_⟩ := particle_tripod_sum w kc lp two three neg test.1 dual.1 cl back xy xz
      unique pb bx ((test.2.1 xy e).mp bx) ((dual.2.1 xz e).mp bx) ph' pi unit
      (am_one_right w rt) rt ih
    exact ⟨I',J',pi,pj,ih,ji,hj⟩
  refine particle_closure_select w kc lp two three neg test.1 dual.1 back xy xz inv
    ph first second fr gr fs gs phaseGap norm mixed exchange.2.2.1 ?_
  intro H' I' ph' unit fixed pi ih
  have base := old.1.2.2 H' I' ph' unit fixed pi ih
  exact ⟨base.2.1,fun axis => (base.2.2 axis).1⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleClosureReturn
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

/-- At every admitted unit, composition in the quadratic carrier characterizes the selected cyclic axes. The direction of the cycle fixes the multiplier. -/
theorem particle_closure_return (given : (∃ x y, Q x y) ∧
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
          let exchange := fun T' : X → X → Prop =>
            TableAction K T' ∧ TableAction L T' ∧ T' e f ∧ T' f e ∧
            ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)
          (∃ T', exchange T') ∧ ∀ T', exchange T' →
            ((∀ H' a, PowerSpace Q e o K r H' → ∃ p, AreaOutput Q e o f H' a p ∧
                ∀ q, AreaOutput Q e o f H' a q → SameRow Q q p) ∧
              (∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
                  ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
                    SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J') ∧
              (let law := fun (H' I' J' : X → X → Prop) =>
                   (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
                     (∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
                       AreaOutput Q e o f J' x u → am_mul Q e o Z u p) ∧
                     (∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
                       AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) ∧
                     PowerSpace Q e o K r (SectionScale Q e o Z J') ∧
                     ∀ D', PowerSpace Q e o K r D' →
                       ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                         AreaOutput Q e o f D' x p) ↔
                         Equivalent D' (SectionScale Q e o Z J')) ∧
                       ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                         AreaOutput Q e o f D' x p) →
                         ∀ c, CyclicMean Q e o t x y z D' c ↔ SameRow Q c Z)
               let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
                 ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
                   AreaOutput Q e o f (SectionScale Q e o d J') x p
               let turn := fun (d : X) (H' : X → X → Prop) =>
                 PowerSpace Q e o K r (SectionScale Q e o d H') ∧
                   (∀ a u s, AreaOutput Q e o f (SectionScale Q e o d H') a u → AreaOutput Q e o f (SectionScale Q e o d H') u s → IntrinsicSum Q a s o) ∧
                   ∀ x y z u v, AreaOutput Q e o f (SectionScale Q e o d H') x y →
                     AreaOutput Q e o f (SectionScale Q e o d H') y z →
                     AreaOutput Q e o f (SectionScale Q e o d H') z u →
                     AreaOutput Q e o f (SectionScale Q e o d H') u v →
                     SameRow Q v x ∧ (SameRow Q z x ↔ SameRow Q x o)
               ∀ H' I' J', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
                 SectionMove T' H' H' → PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
                 SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
                 (CyclicAxis Q e o r t K x y z R' T' H' ↔
                   ∃ D', PowerSpace Q e o K r D' ∧
                     ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                       AreaOutput Q e o f D' x p) ∧
                 (CyclicAxis Q e o r t K x y z R' T' H' →
                   law H' I' J' ∧ law I' J' H' ∧ law J' H' I' ∧
                   ∃ d, Aligned Q e d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d Z e ∧
                     turn d H' ∧ turn d I' ∧ turn d J' ∧
                     returns d H' I' J' ∧ returns d I' J' H' ∧ returns d J' H' I' ∧
                     ∀ c, Aligned Q e c → ¬ SameRow Q c o →
                       (returns c H' I' J' ↔ SameRow Q c d) ∧
                       (returns c I' J' H' ↔ SameRow Q c d) ∧ (returns c J' H' I' ↔ SameRow Q c d)))) ∧
            (∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
              ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
              CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
              PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
              PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
              U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
              (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') ∧
              ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
                (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
                  FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V')) ∧
            (∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
            (∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
              PartnerRead Q e o Z' H' (SectionScale Q e o g H')) ∧
            ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
              SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
              Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t B') ∧
              (∃ V', SplitMotion Q K I' V') ∧ (∃ W', SplitMotion Q K J' W') ∧
              (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
                (∀ x, SectionAdd Q (SectionScale Q e o a H')
                  (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
                SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) ∧
              ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
              ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
              ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
              ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
                ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
                ColumnPair Q e o K r J' J' l)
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
    particle_closure_frame w kc lp two three four neg opp ph bz norm tp tl rl gap roots td aa bb mg mm nn mn me ne dist⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsPhase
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

/-- For a unit norm determinant, any square root has unit norm.
    Its central motion supplies that same gain on every quadratic. -/
theorem particle_turns_phase (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (norm : NormAt Q e o D e) :
    ∃ S', TableAction K S' ∧ PlaneDet Q e o f S' D ∧
      (∀ H', PowerSpace Q e o K r H' → MotionGain Q e o S' H' D) ∧
      ∀ x y u v, S' x u → S' y v → wa Q e f o x y e → wa Q e f o u v D := by
  obtain ⟨c,dc,unit⟩ := norm
  obtain ⟨a,ra,aa⟩ := rr_root w (ad_axis w unit)
  obtain ⟨b,_,ab,_⟩ := am_star_total w ra
  obtain ⟨p,prod,_⟩ := am_total w ra b
  have pp := rr_square_product w aa (rr_square_star w aa ab dc) prod unit
  have ep := (an_order_two w pp).resolve_right
    (fun neg => am_one_live w (ro_proper w (ro_unit w).1 (rr_norm w ab prod) neg).1)
  have one := am_move w prod am_refl am_refl (am_rev ep)
  have self : Equivalent (am_mul Q e o a) (am_mul Q e o a) := fun _ _ => Iff.rfl
  have ck := (hs_phase_central w kc lp ab one self).1
  have det : ∀ x y u v, am_mul Q e o a x u → am_mul Q e o a y v →
      wa Q e f o x y e → wa Q e f o u v D :=
    fun _ _ _ _ xu yv xy => area_scale_right w (wa_scale w xy xu (am_one_right w ra)) yv aa
  obtain ⟨u,eu⟩ := ck.total e
  obtain ⟨v,fv⟩ := ck.total f
  exact ⟨_,ck,⟨u,v,eu,fv,det e f u v eu fv (wa_unit w)⟩,
    fun _ ph => particle_joint_scalar_gain w kc two three self ph (rpow_succ (rpow_one w ra) two aa),det⟩


theorem particle_turns_chain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H')
    (first : MotionGain Q e o R' H' a) (second : MotionGain Q e o S' H' D)
    (Da : am_mul Q e o D a A) :
    MotionGain Q e o (Chain R' S') H' A := by
  rintro x z i k ⟨y,xy,yz⟩ xi zk
  obtain ⟨j,yj⟩ := (particle_span w kc two three ph.1 y).1
  exact am_compose w Da (first x y i j xy xi yj) (second y z j k yz yj zk)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsArea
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

/-- A quadratic area output whose second step reverses each row
    preserves signed area on every pair of inputs. -/
theorem particle_turns_area (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H')
    (square : ∀ x y z, AreaOutput Q e o f H' x y →
      AreaOutput Q e o f H' y z → IntrinsicSum Q x z o) :
    ∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
      wa Q e f o x y a → wa Q e f o u v a := by
  intro x y u v a xu yv xy
  obtain ⟨z,vz,_⟩ := particle_area_total w kc two three ph v
  obtain ⟨_,ab,_⟩ := (an_group w).inverse a
  have zx := wa_scale w (wa_flip w xy ab) (sign_mul w neg (square y v z yv vz))
    (sign_mul w neg (an_swap w ab))
  exact particle_closure_polar w kc two three ph vz xu zx


theorem particle_turns_det (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H')
    (area : ∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
      wa Q e f o x y a → wa Q e f o u v a) :
    PlaneDet Q e o f (AreaOutput Q e o f H') e := by
  obtain ⟨u,eu,_⟩ := particle_area_total w kc two three ph e
  obtain ⟨v,fv,_⟩ := particle_area_total w kc two three ph f
  exact ⟨u,v,eu,fv,area e f u v e eu fv (wa_unit w)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsGain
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

/-- A gain in the order of the two maps is exactly visible on the
    diagonal of the second reading. Cancellation of two is legitimate
    at every input, including blank ones. -/
theorem particle_turns_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rh : Aligned Q e h)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (area : ∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
      wa Q e f o x y a → wa Q e f o u v a)
    (transport : ∀ x u v p q, AreaOutput Q e o f H' x u → AreaOutput Q e o f I' x v →
      AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → am_mul Q e o h q p) :
    MotionGain Q e o (AreaOutput Q e o f H') I' h := by
  intro x u a b xu xa ub
  obtain ⟨v,xv,_⟩ := particle_area_total w kc two three pi x
  obtain ⟨p,up,_⟩ := particle_area_total w kc two three pi u
  obtain ⟨q,vq,_⟩ := particle_area_total w kc two three ph v
  obtain ⟨i,ra,vx⟩ := particle_closure_diagonal w kc two three pi xv xa
  obtain ⟨_,rb,pu⟩ := particle_closure_diagonal w kc two three pi up ub
  obtain ⟨_,hi,_⟩ := am_total w rh i
  have qp := transport x u v p q xu xv up vq
  have hit := wa_scale w (area v x q u i vq xu vx) qp hi
  obtain ⟨c,ha,_⟩ := am_total w rh a
  obtain ⟨_,rc,_⟩ := am_total w (ad_axis w ra) c
  have eq := am_congr w (raq_cross w ra ha rc) hi am_refl am_refl
  have cb := (am_cancel w (ri_two_live w two) rc rb).mpr (am_trans eq (wa_unique w hit pu))
  exact am_move w ha am_refl am_refl cb


/-- Removing the common live normalization leaves the same gain. -/
theorem particle_turns_unscale (w : rw_marked Q e o f M D₀ P)
    (rd : Aligned Q e d) (nd : ¬ SameRow Q d o) (rh : Aligned Q e h)
    (gain : MotionGain Q e o R' (SectionScale Q e o d I') h) :
    MotionGain Q e o R' I' h := by
  intro x y a b xy xa yb
  obtain ⟨p,da,_⟩ := am_total w rd a
  obtain ⟨q,db,_⟩ := am_total w rd b
  obtain ⟨c,ha,_⟩ := am_total w rh a
  have hp := gain x y p q xy ⟨a,xa,da⟩ ⟨b,yb,db⟩
  have cb := (am_cancel w nd (raq_cross w ha da hp) db).mpr am_refl
  exact am_move w ha am_refl am_refl cb

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsSigns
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

/-- The turn fixes its own quadratic and negates its companions.
    The comparison is on the three original graphs. -/
theorem particle_turns_signs (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (rd : Aligned Q e d) (nd : ¬ SameRow Q d o)
    (ph : PowerSpace Q e o K r (SectionScale Q e o d H'))
    (pi : PowerSpace Q e o K r (SectionScale Q e o d I'))
    (pj : PowerSpace Q e o K r (SectionScale Q e o d J'))
    (square : ∀ x y z, AreaOutput Q e o f (SectionScale Q e o d H') x y →
      AreaOutput Q e o f (SectionScale Q e o d H') y z → IntrinsicSum Q x z o)
    (hi : ∀ x u v p q, AreaOutput Q e o f (SectionScale Q e o d H') x u → AreaOutput Q e o f (SectionScale Q e o d I') x v →
      AreaOutput Q e o f (SectionScale Q e o d I') u p → AreaOutput Q e o f (SectionScale Q e o d H') v q → IntrinsicSum Q p q o)
    (jh : ∀ x u v p q, AreaOutput Q e o f (SectionScale Q e o d J') x u → AreaOutput Q e o f (SectionScale Q e o d H') x v →
      AreaOutput Q e o f (SectionScale Q e o d H') u p → AreaOutput Q e o f (SectionScale Q e o d J') v q → IntrinsicSum Q p q o)
    (acts : TableAction K (AreaOutput Q e o f (SectionScale Q e o d H')) ∧ TableAction L (AreaOutput Q e o f (SectionScale Q e o d H'))) :
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let axis := fun (d : X) (H' I' J' : X → X → Prop) =>
      TableAction K (maps d H') ∧ TableAction L (maps d H') ∧
      PlaneDet Q e o f (maps d H') e ∧
      (∀ x y u v a, maps d H' x u → maps d H' y v → wa Q e f o x y a → wa Q e f o u v a) ∧
      MotionGain Q e o (maps d H') H' e ∧ MotionGain Q e o (maps d H') I' g ∧
      MotionGain Q e o (maps d H') J' g
    axis d H' I' J' := by
  intro maps axis
  have area := particle_turns_area w kc two three neg ph square
  have rg := (an_axis w neg).1
  refine ⟨acts.1,acts.2,particle_turns_det w kc two three ph area,area,?_,?_,?_⟩
  · apply particle_turns_unscale w rd nd am_unit
    apply particle_turns_gain w kc two three am_unit ph ph area
    intro x u v p q xu xv up vq
    have pq := an_unique w (square x v q xv vq) (square x u p xu up)
    exact am_move w am_one_left am_refl am_refl pq
  · apply particle_turns_unscale w rd nd rg
    apply particle_turns_gain w kc two three rg ph pi area
    intro x u v p q xu xv up vq
    exact sign_mul w neg (an_swap w (hi x u v p q xu xv up vq))
  apply particle_turns_unscale w rd nd rg
  apply particle_turns_gain w kc two three rg ph pj area
  intro x u v p q xu xv up vq
  exact sign_mul w neg (jh x v u q p xv xu vq up)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsPatterns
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

/-- Every allowed pair of relative signs occurs. The first two
    determine the third and select a witness among the central
    unit action and the three area outputs. -/
theorem particle_turns_patterns (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (aa : am_mul Q e o a a e) (bb : am_mul Q e o b b e) (ab : am_mul Q e o a b c) :
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let axis := fun (d : X) (H' I' J' : X → X → Prop) =>
      TableAction K (maps d H') ∧ TableAction L (maps d H') ∧
      PlaneDet Q e o f (maps d H') e ∧
      (∀ x y u v a, maps d H' x u → maps d H' y v → wa Q e f o x y a → wa Q e f o u v a) ∧
      MotionGain Q e o (maps d H') H' e ∧ MotionGain Q e o (maps d H') I' g ∧
      MotionGain Q e o (maps d H') J' g
    axis d H' I' J' → axis d I' J' H' → axis d J' H' I' →
    ∃ U', TableAction K U' ∧ PlaneDet Q e o f U' e ∧
      MotionGain Q e o U' H' a ∧ MotionGain Q e o U' I' b ∧ MotionGain Q e o U' J' c := by
  intro maps axis h i j
  have useMotion (m n p : X) (ma : SameRow Q m a) (nb : SameRow Q n b)
      (mn : am_mul Q e o m n p) (U' : X → X → Prop) (ck : TableAction K U')
      (det : PlaneDet Q e o f U' e) (gh : MotionGain Q e o U' H' m)
      (gi : MotionGain Q e o U' I' n) (gj : MotionGain Q e o U' J' p) :
      ∃ U', TableAction K U' ∧ PlaneDet Q e o f U' e ∧
      MotionGain Q e o U' H' a ∧ MotionGain Q e o U' I' b ∧ MotionGain Q e o U' J' c := by
    have pc := am_congr w mn ab ma nb
    exact ⟨U',ck,det,
      fun _ _ _ _ xy xi yk => am_move w (gh _ _ _ _ xy xi yk) ma am_refl am_refl,
      fun _ _ _ _ xy xi yk => am_move w (gi _ _ _ _ xy xi yk) nb am_refl am_refl,
      fun _ _ _ _ xy xi yk => am_move w (gj _ _ _ _ xy xi yk) pc am_refl am_refl⟩
  rcases an_order_two w aa with ea|ea
  · rcases an_order_two w bb with eb|eb
    · obtain ⟨S',ck,det,gain,_⟩ := particle_turns_phase w kc lp two three
        (D:=e) ⟨e,am_star_one,am_one_left⟩
      exact useMotion e e e ea eb am_one_left S' ck det (gain H' ph) (gain I' pi) (gain J' pj)
    obtain ⟨ck,_,det,_,gh,gi,gj⟩ := h
    exact useMotion e g g ea (an_unique w neg eb) am_one_left _ ck det gh gi gj
  rcases an_order_two w bb with eb|eb
  · obtain ⟨ck,_,det,_,gi,gj,gh⟩ := i
    exact useMotion g e g (an_unique w neg ea) eb (am_one_right w (an_axis w neg).1) _ ck det gh gi gj
  obtain ⟨ck,_,det,_,gj,gh,gi⟩ := j
  exact useMotion g g e (an_unique w neg ea) (an_unique w neg eb) (sign_unit w neg) _ ck det gh gi gj

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsTransport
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

/-- If a shared motion multiplies the area by D and the quadratic
    by D a, pulling its area output across that motion leaves gain a. -/
theorem particle_turns_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R')
    (det : ∀ x y u v i j, R' x u → R' y v → wa Q e f o x y i →
      am_mul Q e o D i j → wa Q e f o u v j)
    (ph : PowerSpace Q e o K r H') (ra : Aligned Q e a)
    (Da : am_mul Q e o D a c) (gain : MotionGain Q e o R' H' c) :
    ∀ x y u v, AreaOutput Q e o f H' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f H' u z → am_mul Q e o a v z := by
  intro x y u v xy xu yv z uz
  obtain ⟨p,av,_⟩ := am_total w ra v
  have up : AreaOutput Q e o f H' u p := by
    intro l
    obtain ⟨s,sl⟩ := ck.onto l
    obtain ⟨q,i,j,k,b,h,xs,xi,sj,qk,ys,ib,hj⟩ := xy s
    obtain ⟨m,qm⟩ := ck.total q
    obtain ⟨I,uI⟩ := (particle_span w kc two three ph.1 u).1
    obtain ⟨J,lJ⟩ := (particle_span w kc two three ph.1 l).1
    obtain ⟨N,mN⟩ := (particle_span w kc two three ph.1 m).1
    have ci := gain x u i I xu xi uI
    have cj := gain s l j J sl sj lJ
    have ck' := gain q m k N qm qk mN
    obtain ⟨B,cb,_⟩ := am_total w (ad_axis w ci) b
    obtain ⟨A,ch,_⟩ := am_total w (ad_axis w ci) h
    obtain ⟨F,Db,_⟩ := am_total w (ad_axis w Da) b
    have vl := det y s v l b F yv sl ys Db
    have aF := particle_reassociate w (aq_comm w Da ra) Db cb
    exact ⟨m,I,J,N,B,A,(hs_action_linear w kc lp ck).2.2.1 xu sl qm xs,uI,lJ,mN,
      wa_scale w vl av aF,ag_distrib w ib ci cb ch,ag_distrib w hj ch cj ck'⟩
  exact am_move w av am_refl am_refl (particle_area_unique w kc two three ph up uz)


/-- The determinant always has its own inverse. No ratio or
    alignment is supplied by the statement of a gain. -/
theorem particle_turns_ratio (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R')
    (norm : NormAt Q e o D e)
    (det : ∀ x y u v i j, R' x u → R' y v → wa Q e f o x y i →
      am_mul Q e o D i j → wa Q e f o u v j)
    (ph : PowerSpace Q e o K r H') (gain : MotionGain Q e o R' H' c) :
    ∃ a, am_mul Q e o D a c ∧ ∀ x y u v, AreaOutput Q e o f H' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f H' u z → am_mul Q e o a v z := by
  obtain ⟨y,ey⟩ := ck.total e
  obtain ⟨i,ei⟩ := (particle_span w kc two three ph.1 e).1
  obtain ⟨j,yj⟩ := (particle_span w kc two three ph.1 y).1
  have rc := ad_axis w (gain e y i j ey ei yj)
  obtain ⟨u,Du,prod⟩ := norm
  obtain ⟨a,uc,_⟩ := am_total w (am_star_axis w (am_star_rev w Du)) c
  have Da := particle_reassociate w prod uc am_one_left
  exact ⟨a,Da,particle_turns_transport w kc lp two three ck det ph (am_closed w uc rc) Da gain⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsMultiply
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

/-- Read the product at an inverse image of the unit. The unit is
    reached by surjectivity, so no nonvanishing test on an arbitrary
    vector or choice of eigenvector is needed. -/
theorem particle_turns_multiply (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R')
    (left : TableAction K (AreaOutput Q e o f H'))
    (right : TableAction K (AreaOutput Q e o f I'))
    (slide : ∀ x y u v, AreaOutput Q e o f H' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f H' u z → am_mul Q e o a v z)
    (other : ∀ x y u v, AreaOutput Q e o f I' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f I' u z → am_mul Q e o b v z)
    (pair : ∀ x y z u v s, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y z →
      R' x u → R' z e → AreaOutput Q e o f I' u v → AreaOutput Q e o f H' v s →
      SameRow Q s c) : am_mul Q e o a b c := by
  obtain ⟨z,ze⟩ := ck.onto e
  obtain ⟨y,yz⟩ := left.onto z
  obtain ⟨x,xy⟩ := right.onto y
  obtain ⟨u,xu⟩ := ck.total x
  obtain ⟨p,yp⟩ := ck.total y
  obtain ⟨v,uv⟩ := right.total u
  obtain ⟨q,pq⟩ := left.total p
  obtain ⟨s,vs⟩ := left.total v
  have ae := slide y z p e yz yp ze q pq
  have bp := other x y u p xy xu yp v uv
  have bs := (hs_action_linear w kc lp left).2.2.2 pq vs bp
  have qa := am_congr w ae (am_one_right w (ad_axis w ae)) am_refl am_refl
  exact aq_comm w (am_move w bs am_refl qa (pair x y z u v s xy yz xu ze uv vs)) (ad_axis w ae)


/-- Squaring a turn and transporting the resulting reversal gives
    the unit as the square of its relative gain. -/
theorem particle_turns_square (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R')
    (act : TableAction K (AreaOutput Q e o f H'))
    (square : ∀ x y z, AreaOutput Q e o f H' x y →
      AreaOutput Q e o f H' y z → IntrinsicSum Q x z o)
    (slide : ∀ x y u v, AreaOutput Q e o f H' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f H' u z → am_mul Q e o a v z) :
    am_mul Q e o a a e := by
  apply particle_turns_multiply w kc lp ck act act slide slide
  intro x y z u v s xy yz xu ze uv vs
  have ge := (hs_action_linear w kc lp ck).2.2.2 xu ze (sign_mul w neg (square x y z xy yz))
  exact an_unique w (square u v s uv vs) ((an_left w neg).mp ge)


/-- Reproducing the third turn fixes its relative gain as the
    product of the first two. -/
theorem particle_turns_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K R')
    (left : TableAction K (AreaOutput Q e o f H'))
    (right : TableAction K (AreaOutput Q e o f I'))
    (slide : ∀ x y u v, AreaOutput Q e o f H' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f H' u z → am_mul Q e o a v z)
    (other : ∀ x y u v, AreaOutput Q e o f I' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f I' u z → am_mul Q e o b v z)
    (last : ∀ x y u v, AreaOutput Q e o f J' x y → R' x u → R' y v →
      ∀ z, AreaOutput Q e o f J' u z → am_mul Q e o c v z)
    (prod : ∀ x y z, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y z →
      AreaOutput Q e o f J' x z) :
    am_mul Q e o a b c := by
  apply particle_turns_multiply w kc lp ck left right slide other
  intro x y z u v s xy yz xu ze uv vs
  have ce := last x z u e (prod x y z xy yz) xu ze s (prod u v s uv vs)
  exact am_congr w ce (am_one_right w (ad_axis w ce)) am_refl am_refl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsNecessary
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

theorem particle_turns_scale (w : rw_marked Q e o f M D₀ P)
    (gain : MotionGain Q e o R' H' a) :
    MotionGain Q e o R' (SectionScale Q e o d H') a := by
  rintro x y b c xy ⟨i,xi,di⟩ ⟨j,yj,dj⟩
  exact raq_cross w di (gain x y i j xy xi yj) dj


/-- A motion acting by gains on the three quadratics has only its
    determinant and two signs available. All three readings use
    the same determinant, even when it is not the unit. -/
theorem particle_turns_necessary (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r (SectionScale Q e o d H'))
    (pi : PowerSpace Q e o K r (SectionScale Q e o d I'))
    (pj : PowerSpace Q e o K r (SectionScale Q e o d J'))
    (square : ∀ x y z, AreaOutput Q e o f (SectionScale Q e o d H') x y →
      AreaOutput Q e o f (SectionScale Q e o d H') y z → IntrinsicSum Q x z o)
    (squareI : ∀ x y z, AreaOutput Q e o f (SectionScale Q e o d I') x y →
      AreaOutput Q e o f (SectionScale Q e o d I') y z → IntrinsicSum Q x z o)
    (product : ∀ x y z, AreaOutput Q e o f (SectionScale Q e o d I') x y → AreaOutput Q e o f (SectionScale Q e o d H') y z →
      AreaOutput Q e o f (SectionScale Q e o d J') x z)
    (left : TableAction K (AreaOutput Q e o f (SectionScale Q e o d H')))
    (right : TableAction K (AreaOutput Q e o f (SectionScale Q e o d I')))
    (witness : ∃ U', TableAction K U' ∧ TableAction L U' ∧ PlaneDet Q e o f U' D ∧
      MotionGain Q e o U' H' A ∧ MotionGain Q e o U' I' B ∧ MotionGain Q e o U' J' C) :
    NormAt Q e o D e ∧ ∃ a b c, am_mul Q e o D a A ∧ am_mul Q e o D b B ∧
      am_mul Q e o D c C ∧ am_mul Q e o a a e ∧ am_mul Q e o b b e ∧ am_mul Q e o a b c := by
  obtain ⟨U',ck,_,det,gh,gi,gj⟩ := witness
  obtain ⟨m,_,norm,only,area⟩ := particle_alternating_area w kc lp ck
  obtain ⟨a,ma,sa⟩ := particle_turns_ratio w kc lp two three ck norm area ph (particle_turns_scale w gh)
  obtain ⟨b,mb,sb⟩ := particle_turns_ratio w kc lp two three ck norm area pi (particle_turns_scale w gi)
  obtain ⟨c,mc,sc⟩ := particle_turns_ratio w kc lp two three ck norm area pj (particle_turns_scale w gj)
  have md := am_rev (only D det)
  obtain ⟨u,mu,prod⟩ := norm
  exact ⟨⟨u,am_star_move w mu md am_refl,am_move w prod md am_refl am_refl⟩,a,b,c,
    am_move w ma md am_refl am_refl,am_move w mb md am_refl am_refl,am_move w mc md am_refl am_refl,
    particle_turns_square w kc lp neg ck left square sa,
    particle_turns_square w kc lp neg ck right squareI sb,
    particle_turns_product w kc lp ck left right sa sb sc product⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsClassify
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

/-- Complete image of the three gain measurements, together with
    the signed area multiplier. A unit determinant is not imposed.
    Neither the signs nor the scale are chosen in the forward test. -/
theorem particle_turns_classify (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph₀ : PowerSpace Q e o K r H') (pi₀ : PowerSpace Q e o K r I')
    (pj₀ : PowerSpace Q e o K r J')
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r (SectionScale Q e o d H'))
    (pi : PowerSpace Q e o K r (SectionScale Q e o d I'))
    (pj : PowerSpace Q e o K r (SectionScale Q e o d J'))
    (square : ∀ x y z, AreaOutput Q e o f (SectionScale Q e o d H') x y →
      AreaOutput Q e o f (SectionScale Q e o d H') y z → IntrinsicSum Q x z o)
    (squareI : ∀ x y z, AreaOutput Q e o f (SectionScale Q e o d I') x y →
      AreaOutput Q e o f (SectionScale Q e o d I') y z → IntrinsicSum Q x z o)
    (product : ∀ x y z, AreaOutput Q e o f (SectionScale Q e o d I') x y → AreaOutput Q e o f (SectionScale Q e o d H') y z →
      AreaOutput Q e o f (SectionScale Q e o d J') x z) :
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let axis := fun (d : X) (H' I' J' : X → X → Prop) =>
      TableAction K (maps d H') ∧ TableAction L (maps d H') ∧
      PlaneDet Q e o f (maps d H') e ∧
      (∀ x y u v a, maps d H' x u → maps d H' y v → wa Q e f o x y a → wa Q e f o u v a) ∧
      MotionGain Q e o (maps d H') H' e ∧ MotionGain Q e o (maps d H') I' g ∧
      MotionGain Q e o (maps d H') J' g
    axis d H' I' J' → axis d I' J' H' → axis d J' H' I' →
    ∀ D A B C, (∃ U', TableAction K U' ∧ TableAction L U' ∧ PlaneDet Q e o f U' D ∧
      MotionGain Q e o U' H' A ∧ MotionGain Q e o U' I' B ∧ MotionGain Q e o U' J' C) ↔
      NormAt Q e o D e ∧ ∃ a b c, am_mul Q e o D a A ∧ am_mul Q e o D b B ∧
      am_mul Q e o D c C ∧ am_mul Q e o a a e ∧ am_mul Q e o b b e ∧ am_mul Q e o a b c := by
  intro maps axis h i j D A B C
  constructor
  · exact particle_turns_necessary w kc lp two three neg ph pi pj square squareI product h.1 i.1
  rintro ⟨norm,a,b,c,Da,Db,Dc,aa,bb,ab⟩
  obtain ⟨U',ku,⟨x,y,ex,fy,xy⟩,gh,gi,gj⟩ :=
    particle_turns_patterns w kc lp two three neg ph₀ pi₀ pj₀ aa bb ab (d:=d) h i j
  obtain ⟨S',ks,_,gain,area⟩ := particle_turns_phase w kc lp two three norm
  obtain ⟨u,xu⟩ := ks.total x
  obtain ⟨v,yv⟩ := ks.total y
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have ck := action_chain ku ks
  exact ⟨Chain U' S',ck,(hs_same_group sol _).2.mp ck,
    ⟨u,v,⟨x,ex,xu⟩,⟨y,fy,yv⟩,area x y u v xu yv xy⟩,
    particle_turns_chain w kc two three ph₀ gh (gain H' ph₀) Da,
    particle_turns_chain w kc two three pi₀ gi (gain I' pi₀) Db,
    particle_turns_chain w kc two three pj₀ gj (gain J' pj₀) Dc⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsPair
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

/-- A perpendicular reversal pinned at the two frame points recovers the
    original pairing by taking area with the reversed second input. -/
theorem particle_turns_pair (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e)
    (pin : Z' e f)
    (yv : Z' y v) : wa Q e f o x v a ↔ ap_value Q e o x y a := by
  obtain ⟨i,j,ri,rj,_,jf,sum⟩ := particle_frame_at w x
  obtain ⟨u,ey,_⟩ := ap_total w e y
  obtain ⟨l,fy,_⟩ := ap_total w f y
  have vf := ((particle_reverse_pair w kc lp rev.1).mp rev pin yv u).mp ey
  obtain ⟨b,ve,_⟩ := ap_total w v e
  obtain ⟨h,ev,_⟩ := ap_total w e v
  obtain ⟨k,yf,_⟩ := ap_total w y f
  have hk := particle_reverse_skew w kc lp rev cells e y f v h k pin yv ev yf
  obtain ⟨m,bl⟩ := (an_group w).reversible.toProbeSum.total b l
  have om := ap_star_add w (aq_star w ev ve) (aq_star w yf fy) hk bl
  have zero := am_star_congr w om am_star_zero am_refl
  have fl := wa_flip w (wa_first w ve) ((ag_rows w am_refl am_refl zero).mp bl)
  obtain ⟨p,iu,_⟩ := am_total w ri u
  obtain ⟨q,jl,_⟩ := am_total w rj l
  obtain ⟨s,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  have area := wa_add w (wa_scale w (wa_second w vf) (am_one_right w ri) iu)
    (wa_scale w fl jf jl) sum pq
  have pair := ap_add w (ap_linear w ey (am_one_right w ri) iu) (ap_linear w fy jf jl) sum pq
  exact ⟨fun d => ap_compat w pair am_refl am_refl (wa_unique w area d),
    fun d => wa_compat w area am_refl am_refl (ap_unique w pair d)⟩


/-- Reversing both arguments conjugates signed area. -/
theorem particle_turns_conjugate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e)
    (pin : Z' e f)
    (xu : Z' x u) (yv : Z' y v) (xy : wa Q e f o x y a) (ab : am_star Q e o a b) :
    wa Q e f o u v b := by
  obtain ⟨z,uz⟩ := rev.1 u
  have xz := (particle_reverse_square w kc lp rev).mp cells x u z xu uz
  obtain ⟨_,ac,_⟩ := (an_group w).inverse a
  have yz := area_scale_right w (wa_flip w xy ac) (sign_mul w neg xz) (sign_mul w neg (an_swap w ac))
  have yu := (particle_turns_pair w kc lp rev cells pin uz).mp yz
  exact (particle_turns_pair w kc lp rev cells pin yv).mpr (ap_swap w yu ab)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsReverse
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

/-- A quadratic which reproduces its partner carries its area
    output through the pinned reversal. No inverse on names is needed. -/
theorem particle_turns_reverse (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e)
    (pin : Z' e f)
    (ph : PowerSpace Q e o K r H') (partner : PartnerRead Q e o Z' H' H')
    (xu : Z' x u) (yv : Z' y v) (xy : AreaOutput Q e o f H' x y) :
    AreaOutput Q e o f H' u v := by
  intro l
  obtain ⟨s,m,sm,ml⟩ := particle_partner_onto w kc lp rev cells l
  obtain ⟨z,i,j,k,b,p,xs,xi,sj,zk,ys,ib,pj⟩ := xy s
  obtain ⟨q,zq⟩ := rev.1 z
  obtain ⟨I,ui⟩ := (particle_span w kc two three ph.1 u).1
  obtain ⟨J,mj⟩ := (particle_span w kc two three ph.1 m).1
  obtain ⟨C,qc⟩ := (particle_span w kc two three ph.1 q).1
  obtain ⟨B,_,bb,_⟩ := am_star_total w (wa_aligned w ys)
  have vm := particle_turns_conjugate w kc lp neg rev cells pin yv sm ys bb
  obtain ⟨D,step⟩ := (an_group w).reversible.toProbeSum.total I B
  obtain ⟨E,last⟩ := (an_group w).reversible.toProbeSum.total D J
  have pd := ap_star_add w (partner x u i I xu xi ui) bb ib step
  have ke := ap_star_add w pd (partner s m j J sm sj mj) pj last
  have ec := am_star_congr w ke (partner z q k C zq zk qc) am_refl
  have um := (particle_reverse_linear w kc lp rev).1 xu sm zq xs
  exact ⟨q,I,J,C,B,D,(ag_rows w am_refl ml am_refl).mp um,ui,
    particle_partner_input w kc ph.1 mj ml,qc,wa_compat w vm am_refl ml am_refl,
    step,(ag_rows w am_refl am_refl ec).mp last⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsAction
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

/-- Saturation of the output and exact preservation of the pairing
    suffice for actions on the two tables, including surjectivity. -/
theorem particle_turns_action (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H')
    (keep : ∀ x y u v a, AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
      ap_value Q e o x y a → ap_value Q e o u v a) :
    TableAction K (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f H') := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have ck : TableAction K (AreaOutput Q e o f H') := by
    apply hs_pair_to_action w kc lp
    · intro x
      obtain ⟨u,xu,_⟩ := particle_area_total w kc two three ph x
      exact ⟨u,xu⟩
    · intro x y z xy yz l
      obtain ⟨u,i,j,k,b,p,xl,xi,lj,uk,yl,ib,pj⟩ := xy l
      exact ⟨u,i,j,k,b,p,xl,xi,lj,uk,wa_compat w yl yz am_refl am_refl,ib,pj⟩
    exact fun {_ _ _ _ _} => keep _ _ _ _ _
  exact ⟨ck,(hs_same_group sol _).2.mp ck⟩


/-- The pinned reversal converts area preservation into preservation
    of the pairing on precisely the same inputs. -/
theorem particle_turns_seed (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e)
    (pin : Z' e f)
    (ph : PowerSpace Q e o K r H') (partner : PartnerRead Q e o Z' H' H')
    (square : ∀ x y z, AreaOutput Q e o f H' x y →
      AreaOutput Q e o f H' y z → IntrinsicSum Q x z o) :
    TableAction K (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f H') := by
  apply particle_turns_action w kc lp two three ph
  intro x y u v a xu yv xy
  obtain ⟨p,yp⟩ := rev.1 y
  obtain ⟨q,vq⟩ := rev.1 v
  have xp := (particle_turns_pair w kc lp rev cells pin yp).mpr xy
  have pq := particle_turns_reverse w kc lp two three neg rev cells pin ph partner yp vq yv
  exact (particle_turns_pair w kc lp rev cells pin vq).mp
    (particle_turns_area w kc two three neg ph square x p u q a xu pq xp)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsCycle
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

/-- The same motion transports the quadratic, the area output and
    both arguments of the pairing. Hence the next output in the
    cycle preserves the two tables as well. -/
theorem particle_turns_cycle (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S') (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v a, R' x u → R' y v → wa Q e f o x y a → wa Q e f o u v a)
    (pi : PowerSpace Q e o K r I') (ih : SectionMove R' I' H')
    (act : TableAction K (AreaOutput Q e o f H')) :
    TableAction K (AreaOutput Q e o f I') ∧ TableAction L (AreaOutput Q e o f I') := by
  apply particle_turns_action w kc lp two three pi
  intro x y u v a xu yv xy
  obtain ⟨i,xi⟩ := ck.total x
  obtain ⟨j,yj⟩ := ck.total y
  obtain ⟨p,up⟩ := ck.total u
  obtain ⟨q,vq⟩ := ck.total v
  have ip := particle_closure_move w kc lp ck dk inv area ih xi up xu
  have jq := particle_closure_move w kc lp ck dk inv area ih yj vq yv
  have ij := (hs_action_linear w kc lp ck).1 xi yj xy
  exact (particle_primitive_move w kc lp ck vq u p up a).mpr
    ((hs_action_linear w kc lp act).1 ip jq ij)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsEntry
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

/-- The cyclic mean can be read off the first diagonal entry of
    the area output. No product or isometry is used here. -/
theorem particle_turns_entry (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e)
    (rs : Aligned Q e s) (ps : PowerSpace Q e o K r (SectionScale Q e o s H'))
    (eu : AreaOutput Q e o f (SectionScale Q e o s H') e u) :
    ap_value Q e o u e s := by
  obtain ⟨i,j,k,ri,rj,rk,fitted⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  have ej := (mixed H' i j k ph ri rj rk fitted e).mp unit
  have fit : PlaneFit Q e o H' (BlockTwo Q e o f) i e k o := by
    intro l A B C D block
    obtain ⟨_,hit,blend⟩ := fitted l A B C D block
    exact ⟨_,hit,particle_blend_move w blend ⟨am_refl,am_rev ej,am_refl,am_refl⟩⟩
  obtain ⟨q,eq,_⟩ := particle_area_total w kc two three ph e
  obtain ⟨a,sq,_⟩ := am_total w rs q
  obtain ⟨_,ii⟩ := (an_group w).reversible.toProbeSum.total i i
  obtain ⟨_,kk⟩ := (an_group w).reversible.toProbeSum.total k k
  have basis := particle_primitive_basis w
  obtain ⟨_,_,_,_,_,qc,_,_,no,ec,_,_⟩ :=
    particle_area_coords w kc two three ph ri rk fit ii kk basis.2.1 basis.2.2.2 eq
  have zero := (am_zero w no).mpr (.inr am_refl)
  have ce := (an_group w).single ((ag_rows w am_refl zero am_refl).mp ec)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  have ae := ap_linear w (ap_compat w qc am_refl am_refl ce) sq (am_one_right w rs)
  exact ap_compat w ae (particle_area_unique w kc two three ps (particle_closure_scale w eq sq) eu)
    am_refl am_refl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsNorm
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

/-- The squared norm of the unique normalization is the same
    third already recovered from the centered weights. -/
theorem particle_turns_norm (w : rw_marked Q e o f M D₀ P)
    (norm : NormAt Q e o h t) (sh : am_mul Q e o s h e)
    (td : am_mul Q e o t d e) : NormAt Q e o s d := by
  obtain ⟨n,sn⟩ := scalar_norm w (ad_axis w sh)
  have tn := norm_mul w norm sn (am_reverse w sh) ⟨e,am_star_one,am_one_left⟩
  have nt : ¬ SameRow Q t o := fun z => am_one_live w ((am_zero w td).mpr (.inl z))
  have nd := (am_cancel w nt tn td).mpr am_refl
  obtain ⟨u,su,prod⟩ := sn
  exact ⟨u,su,am_move w prod am_refl am_refl nd⟩


/-- Once one coordinate norm of a unit point is fixed the other
    is determined, in either order of the frame. -/
theorem particle_turns_complement (w : rw_marked Q e o f M D₀ P)
    (frame : PlaneFrame Q e o e u v)
    (dp : IntrinsicSum Q d p e) (xx : ap_value Q e o x x e)
    (xa : ap_value Q e o x u a) (xb : ap_value Q e o x v b)
    (ad : NormAt Q e o a d) : NormAt Q e o b p := by
  obtain ⟨i,ai,da⟩ := ad
  obtain ⟨q,j,bj,qb⟩ := scalar_norm w xb.1
  obtain ⟨z,dq⟩ := (an_group w).reversible.toProbeSum.total d q
  have atX := particle_frame_restore w frame xa xb
  have xe := ap_unique w (particle_frame_comparison w frame atX atX ai bj da qb dq) xx
  have qp := (an_group w).cancel dq dp xe
  exact ⟨j,bj,am_move w qb am_refl am_refl qp⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsSigned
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

/-- Evaluate the critical gap twice at the negative centered weight.
    The opposite input is the positive third. This determines the
    ordinary square of the inverse without a convention on a root. -/
theorem particle_turns_signed (w : rw_marked Q e o f M D₀ P)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t) (sh : am_mul Q e o s h e)
    (td : am_mul Q e o t d e) (dl : IntrinsicSum Q d l o) :
    am_mul Q e o s s l := by
  have hs := am_reverse w sh
  have nh : ¬ SameRow Q h o := fun z => am_one_live w ((am_zero w hs).mpr (.inl z))
  obtain ⟨u,hl,_⟩ := am_total w (ad_axis w hs) l
  have hu := particle_closure_gap w phases gap norm (an_swap w dl) hl td
  have us := (am_cancel w nh hu hs).mpr am_refl
  exact particle_reassociate w sh (am_move w hl am_refl am_refl us) am_one_left


/-- Both diagonal entries have the same ordinary square. They
    are each other's conjugates, so their product is positive. -/
theorem particle_turns_opposite (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (ns : ¬ SameRow Q s o)
    (dl : IntrinsicSum Q d l o) (sd : NormAt Q e o s d)
    (ss : am_mul Q e o s s l) (sk : IntrinsicSum Q s k o) :
    am_star Q e o s k ∧ am_mul Q e o k k l := by
  have gs := sign_mul w neg sk
  have prod := raq_cross w gs ss (sign_mul w neg (an_swap w dl))
  obtain ⟨b,sb,sb'⟩ := sd
  have bk := (am_cancel w ns sb' prod).mpr am_refl
  exact ⟨am_star_move w sb am_refl bk,rr_square_product w (sign_unit w neg) ss gs am_one_left⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsMix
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

/-- A normalized turn sends each of the two linear probes to a
    point with the same two measured coordinate norms. Neither
    original linear reading can therefore have a scalar gain. -/
theorem particle_turns_mix (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e)
    (rs : Aligned Q e s) (ps : PowerSpace Q e o K r (SectionScale Q e o s H'))
    (sd : NormAt Q e o s d) (dp : IntrinsicSum Q d p e)
    (ns : ¬ SameRow Q s o) (dl : IntrinsicSum Q d l o)
    (ss : am_mul Q e o s s l) (np : ¬ SameRow Q p o)
    (ck : TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))) :
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let mix := fun (s : X) (H' : X → X → Prop) =>
      (∀ u v, maps s H' e u → maps s H' f v →
        F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
          am_star Q e o s k ∧ am_mul Q e o k k l ∧
        NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
      (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
      (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
    mix s H' := by
  intro maps mix
  have basis := particle_primitive_basis w
  have fe := ap_swap w basis.2.2.2 am_star_zero
  have swapped : PlaneFrame Q e o e f e := ⟨basis.1,basis.2.2.1,basis.2.1,fe⟩
  have read : ∀ u v, maps s H' e u → maps s H' f v →
      F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
        am_star Q e o s k ∧ am_mul Q e o k k l ∧
        NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p := by
    intro u v eu fv
    have ue := particle_turns_entry w kc two three mixed ph unit rs ps eu
    have ve := particle_closure_polar w kc two three ps eu fv (wa_first w ue)
    obtain ⟨k,sk,_⟩ := (an_group w).inverse s
    have vk := wa_other w (wa_flip w ve sk)
    obtain ⟨i,ui,_⟩ := ap_total w u f
    obtain ⟨j,vj,_⟩ := ap_total w v e
    obtain ⟨l,kl⟩ := scalar_norm w vk.1
    have el := norm_mul w ⟨g,an_self w neg,sign_unit w neg⟩ sd (sign_mul w neg sk) kl
    have ld := am_congr w el am_one_left am_refl am_refl
    obtain ⟨b,kb,prod⟩ := kl
    have kd : NormAt Q e o k d := ⟨b,kb,am_move w prod am_refl am_refl ld⟩
    have uu := (hs_action_linear w kc lp ck).1 eu eu basis.2.1
    have vv := (hs_action_linear w kc lp ck).1 fv fv basis.2.2.1
    obtain ⟨star,kk⟩ := particle_turns_opposite w neg ns dl sd ss sk
    exact ⟨(first u s).mpr ue,i,j,k,(second u i).mpr ui,(first v j).mpr vj,(second v k).mpr vk,
      sk,star,kk,kd,particle_turns_complement w basis dp uu ue ui sd,
      particle_turns_complement w swapped dp vv vk vj kd⟩
  obtain ⟨u,eu⟩ := ck.total e
  obtain ⟨v,fv⟩ := ck.total f
  obtain ⟨_,i,j,k,ui,vj,_,_,_,_,_,ip,jp⟩ := read u v eu fv
  refine ⟨read,?_,?_⟩
  · rintro ⟨a,gain⟩
    have aj := gain f v o j fv ((first f o).mpr fe) vj
    exact np ((norm_zero w jp).mpr ((am_zero w aj).mpr (.inr am_refl)))
  rintro ⟨b,gain⟩
  have bi := gain e u o i eu ((second e o).mpr basis.2.2.2) ui
  exact np ((norm_zero w ip).mpr ((am_zero w bi).mpr (.inr am_refl)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsPartner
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

/-- The gap is skew under the recovered involution. Its inverse
    cancels precisely the minus sign in the partner reading. -/
theorem particle_turns_partner (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t) (dh : am_mul Q e o d h e)
    (partner : PartnerRead Q e o Z' H' (SectionScale Q e o g H')) :
    PartnerRead Q e o Z' (SectionScale Q e o d H') (SectionScale Q e o d H') := by
  obtain ⟨c,hc,_⟩ := norm
  obtain ⟨_,sum⟩ := (an_group w).reversible.toProbeSum.total h c
  have line := (particle_factor_six w phases).2.1
  have zero := (residual_line w (ad_axis w phases.2.2) phases.2.1 gap hc sum).mpr line
  have gh := sign_mul w neg ((ag_rows w am_refl am_refl zero).mp sum)
  obtain ⟨D,_,star,_⟩ := am_star_total w (ad_axis w dh)
  obtain ⟨s,Dc,_⟩ := am_total w (am_star_axis w (am_star_rev w star)) c
  have se := am_star_congr w (ac_star_product w star hc dh Dc) am_star_one am_refl
  have hd := aq_comm w dh (am_star_axis w hc)
  have cd := am_compose w gh hd (am_one_right w (ad_axis w gh))
  have Dg := particle_reassociate w (am_move w Dc am_refl am_refl se) cd am_one_left
  rintro x y p q xy ⟨i,xi,di⟩ ⟨j,yj,dj⟩
  obtain ⟨k,gj,_⟩ := am_total w (ad_axis w gh) j
  exact ac_star_product w star (partner x y i k xy xi ⟨j,yj,gj⟩) di
    (particle_reassociate w Dg gj dj)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsJoint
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

/-- Work on the very same cycle and at the unique scale fixed by
    composition. All signs and coordinate measurements below are
    consequences. The gain classification runs in both directions. -/
theorem particle_turns_joint (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ck : TableAction K R') (dk : TableAction K S') (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v a, R' x u → R' y v → wa Q e f o x y a → wa Q e f o u v a)
    (phases : SixthPair Q e o a b) (gap : IntrinsicSum Q b h a)
    (norm : NormAt Q e o h t)
    (td : am_mul Q e o t d e) (dp : IntrinsicSum Q d p e) (dl : IntrinsicSum Q d l o)
    (np : ¬ SameRow Q p o)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I')
    (mh : CyclicMean Q e o t x y z H' e)
    (mi : CyclicMean Q e o t x y z I' e)
    (mj : CyclicMean Q e o t x y z J' e)
    (partner : ∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
      PartnerRead Q e o Z' H' (SectionScale Q e o g H'))
    (rs : Aligned Q e s) (ns : ¬ SameRow Q s o) (sh : am_mul Q e o s h e) :
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    let turn := fun (d : X) (H' : X → X → Prop) =>
      PowerSpace Q e o K r (SectionScale Q e o d H') ∧
        (∀ a u s, AreaOutput Q e o f (SectionScale Q e o d H') a u → AreaOutput Q e o f (SectionScale Q e o d H') u s → IntrinsicSum Q a s o) ∧
        ∀ x y z u v, AreaOutput Q e o f (SectionScale Q e o d H') x y →
          AreaOutput Q e o f (SectionScale Q e o d H') y z →
          AreaOutput Q e o f (SectionScale Q e o d H') z u →
          AreaOutput Q e o f (SectionScale Q e o d H') u v →
          SameRow Q v x ∧ (SameRow Q z x ↔ SameRow Q x o)
    let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
    let axis := fun (d : X) (H' I' J' : X → X → Prop) =>
      TableAction K (maps d H') ∧ TableAction L (maps d H') ∧
      PlaneDet Q e o f (maps d H') e ∧
      (∀ x y u v a, maps d H' x u → maps d H' y v → wa Q e f o x y a → wa Q e f o u v a) ∧
      MotionGain Q e o (maps d H') H' e ∧ MotionGain Q e o (maps d H') I' g ∧
      MotionGain Q e o (maps d H') J' g
    let mix := fun (s : X) (H' : X → X → Prop) =>
      (∀ u v, maps s H' e u → maps s H' f v →
        F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
          am_star Q e o s k ∧ am_mul Q e o k k l ∧
          NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
      (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
      (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
    turn s H' → turn s I' → turn s J' →
    returns s H' I' J' → returns s I' J' H' → returns s J' H' I' →
    am_mul Q e o s s l ∧ NormAt Q e o s d ∧
    mix s H' ∧ mix s I' ∧ mix s J' ∧
    axis s H' I' J' ∧ axis s I' J' H' ∧ axis s J' H' I' ∧
    (∀ D A B C, (∃ U', TableAction K U' ∧ TableAction L U' ∧ PlaneDet Q e o f U' D ∧
      MotionGain Q e o U' H' A ∧ MotionGain Q e o U' I' B ∧ MotionGain Q e o U' J' C) ↔
      NormAt Q e o D e ∧ ∃ a b c, am_mul Q e o D a A ∧ am_mul Q e o D b B ∧
      am_mul Q e o D c C ∧ am_mul Q e o a a e ∧ am_mul Q e o b b e ∧ am_mul Q e o a b c) := by
  intro returns turn maps axis mix th ti tj hi ij jh
  have basis := particle_primitive_basis w
  obtain ⟨Z',rev,cells,pin⟩ := (particle_reverse_all w kc lp basis.2.1).mp basis
  have read := particle_turns_partner w neg phases gap norm sh (partner Z' rev cells pin)
  have ah := particle_turns_seed w kc lp two three neg rev cells pin th.1 read th.2.1
  have ai := particle_turns_cycle w kc lp two three ck dk inv area ti.1
    (section_scale (F:=I') (G:=H') (R:=R') (a:=s) ih) ah.1
  have aj := particle_turns_cycle w kc lp two three ck dk inv area tj.1
    (section_scale (F:=J') (G:=I') (R:=R') (a:=s) ji) ai.1
  have one := particle_closure_symmetry w kc two three th.1 ti.1 tj.1 hi
  have two' := particle_closure_symmetry w kc two three ti.1 tj.1 th.1 ij
  have last := particle_closure_symmetry w kc two three tj.1 th.1 ti.1 jh
  have h1 := particle_turns_signs w kc two three neg rs ns th.1 ti.1 tj.1 th.2.1 one last ah
  have i1 := particle_turns_signs w kc two three neg rs ns ti.1 tj.1 th.1 ti.2.1 two' one ai
  have j1 := particle_turns_signs w kc two three neg rs ns tj.1 th.1 ti.1 tj.2.1 last two' aj
  have sd := particle_turns_norm w norm sh td
  have ss := particle_turns_signed w phases gap norm sh td dl
  exact ⟨ss,sd,
    particle_turns_mix w kc lp two three neg first second mixed ph mh rs th.1 sd dp ns dl ss np ah.1,
    particle_turns_mix w kc lp two three neg first second mixed pi mi rs ti.1 sd dp ns dl ss np ai.1,
    particle_turns_mix w kc lp two three neg first second mixed pj mj rs tj.1 sd dp ns dl ss np aj.1,
    h1,i1,j1,particle_turns_classify w kc lp two three ph pi pj neg th.1 ti.1 tj.1
      th.2.1 ti.2.1 hi h1 i1 j1⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsFrame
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

/-- Keep both the earlier weights and the three gains in one frame. -/
theorem particle_turns_frame (w : rw_marked Q e o f M D₀ P)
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
      let exchange := fun T' : X → X → Prop =>
        TableAction K T' ∧ TableAction L T' ∧ T' e f ∧ T' f e ∧
        ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)
      (∃ T', exchange T') ∧ ∀ T', exchange T' →
        ((∀ H' a, PowerSpace Q e o K r H' → ∃ p, AreaOutput Q e o f H' a p ∧
            ∀ q, AreaOutput Q e o f H' a q → SameRow Q q p) ∧
          (∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
              ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
                SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J') ∧
          (let law := fun (H' I' J' : X → X → Prop) =>
               (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
                 (∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
                   AreaOutput Q e o f J' x u → am_mul Q e o Z u p) ∧
                 (∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
                   AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) ∧
                 PowerSpace Q e o K r (SectionScale Q e o Z J') ∧
                 ∀ D', PowerSpace Q e o K r D' →
                   ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                     AreaOutput Q e o f D' x p) ↔
                     Equivalent D' (SectionScale Q e o Z J')) ∧
                   ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                     AreaOutput Q e o f D' x p) →
                     ∀ c, CyclicMean Q e o t x y z D' c ↔ SameRow Q c Z)
           let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
             ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
               AreaOutput Q e o f (SectionScale Q e o d J') x p
           let turn := fun (d : X) (H' : X → X → Prop) =>
             PowerSpace Q e o K r (SectionScale Q e o d H') ∧
               (∀ a u s, AreaOutput Q e o f (SectionScale Q e o d H') a u → AreaOutput Q e o f (SectionScale Q e o d H') u s → IntrinsicSum Q a s o) ∧
               ∀ x y z u v, AreaOutput Q e o f (SectionScale Q e o d H') x y →
                 AreaOutput Q e o f (SectionScale Q e o d H') y z →
                 AreaOutput Q e o f (SectionScale Q e o d H') z u →
                 AreaOutput Q e o f (SectionScale Q e o d H') u v →
                 SameRow Q v x ∧ (SameRow Q z x ↔ SameRow Q x o)
           let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
           let axis := fun (d : X) (H' I' J' : X → X → Prop) =>
             TableAction K (maps d H') ∧ TableAction L (maps d H') ∧
             PlaneDet Q e o f (maps d H') e ∧
             (∀ x y u v a, maps d H' x u → maps d H' y v → wa Q e f o x y a → wa Q e f o u v a) ∧
             MotionGain Q e o (maps d H') H' e ∧ MotionGain Q e o (maps d H') I' g ∧
             MotionGain Q e o (maps d H') J' g
           let mix := fun (s : X) (H' : X → X → Prop) =>
             (∀ u v, maps s H' e u → maps s H' f v →
               F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
                 am_star Q e o s k ∧ am_mul Q e o k k l ∧
                 NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
             (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
             (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
           ∀ H' I' J', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
             SectionMove T' H' H' → PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
             SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
             (CyclicAxis Q e o r t K x y z R' T' H' ↔
               ∃ D', PowerSpace Q e o K r D' ∧
                 ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                   AreaOutput Q e o f D' x p) ∧
             (CyclicAxis Q e o r t K x y z R' T' H' →
               law H' I' J' ∧ law I' J' H' ∧ law J' H' I' ∧
               ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
                 turn s H' ∧ turn s I' ∧ turn s J' ∧
                 returns s H' I' J' ∧ returns s I' J' H' ∧ returns s J' H' I' ∧
                 am_mul Q e o s s l ∧ NormAt Q e o s d ∧
                 mix s H' ∧ mix s I' ∧ mix s J' ∧
                 axis s H' I' J' ∧ axis s I' J' H' ∧ axis s J' H' I' ∧
                 (∀ D A B C, (∃ U', TableAction K U' ∧ TableAction L U' ∧ PlaneDet Q e o f U' D ∧
                   MotionGain Q e o U' H' A ∧ MotionGain Q e o U' I' B ∧ MotionGain Q e o U' J' C) ↔
                   NormAt Q e o D e ∧ ∃ a b c, am_mul Q e o D a A ∧ am_mul Q e o D b B ∧
                   am_mul Q e o D c C ∧ am_mul Q e o a a e ∧ am_mul Q e o b b e ∧ am_mul Q e o a b c) ∧
                 ∀ c, Aligned Q e c → ¬ SameRow Q c o →
                   (returns c H' I' J' ↔ SameRow Q c s) ∧
                   (returns c I' J' H' ↔ SameRow Q c s) ∧ (returns c J' H' I' ↔ SameRow Q c s)))) ∧
        (∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
          ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
          CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
          PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
          PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
          U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
          (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') ∧
          ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
            (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
              FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V')) ∧
        (∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
        (∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
          PartnerRead Q e o Z' H' (SectionScale Q e o g H')) ∧
        ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
          SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
          Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t B') ∧
          (∃ V', SplitMotion Q K I' V') ∧ (∃ W', SplitMotion Q K J' W') ∧
          (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
            (∀ x, SectionAdd Q (SectionScale Q e o a H')
              (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
            SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) ∧
          ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
          ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
          ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
          ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
            ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
            ColumnPair Q e o K r J' J' l) := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,apart,ex,all⟩ :=
    particle_closure_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots td aa bb mn mm nn prod me ne diff
  have cycle := particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz
  have mixed := particle_cyclic_mixed w two three neg mn row left right cycle.1
  have np : ¬ SameRow Q p o := fun po => ri_two_live w two ((am_zero w tp).mpr (.inr po))
  have area : ∀ x y u v a, R' x u → R' y v → wa Q e f o x y a → wa Q e f o u v a :=
    fun _ _ _ _ _ => particle_closure_area w first second fr gr ph.2.2
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,apart,ex,?_⟩
  intro T' exchange
  have old := all T' exchange
  refine ⟨⟨old.1.1,old.1.2.1,?_⟩,old.2⟩
  intro law' returns turn maps axis mix' H' I' J' ph' unit fixed pi pj ih ji hj
  obtain ⟨test',complete⟩ := old.1.2.2 H' I' J' ph' unit fixed pi pj ih ji hj
  refine ⟨test',?_⟩
  intro chosen
  obtain ⟨uv,vw,wu,s,rs,ns,sh,th,ti,tj,hi,ij,jh,only'⟩ := complete chosen
  have mi := (cycle.2.1 I' H' ph' ih e).mpr unit
  have mj := (cycle.2.1 J' I' pi ji e).mpr mi
  have partner := (old.2.2 H' chosen).1
  obtain ⟨ss,sd,mh,mi',mj',ah,ai,aj,classes⟩ :=
    particle_turns_joint w kc lp two three neg test.1 dual.1 inv area ph phaseGap norm
      td dp dl' np first second mixed ph' pi pj ih ji unit mi mj partner rs ns sh th ti tj hi ij jh
  exact ⟨uv,vw,wu,s,rs,ns,sh,th,ti,tj,hi,ij,jh,ss,sd,mh,mi',mj',ah,ai,aj,classes,only'⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTurnsReturn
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

/-- At every admitted unit, the three turns act on both tables.
    Their coordinate readings recover the centered thirds, and their
    joint signs exhaust the relative gains of the three quadratics. -/
theorem particle_turns_return (given : (∃ x y, Q x y) ∧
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
          let exchange := fun T' : X → X → Prop =>
            TableAction K T' ∧ TableAction L T' ∧ T' e f ∧ T' f e ∧
            ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)
          (∃ T', exchange T') ∧ ∀ T', exchange T' →
            ((∀ H' a, PowerSpace Q e o K r H' → ∃ p, AreaOutput Q e o f H' a p ∧
                ∀ q, AreaOutput Q e o f H' a q → SameRow Q q p) ∧
              (∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
                  ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
                    SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J') ∧
              (let law := fun (H' I' J' : X → X → Prop) =>
                   (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
                     (∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
                       AreaOutput Q e o f J' x u → am_mul Q e o Z u p) ∧
                     (∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
                       AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) ∧
                     PowerSpace Q e o K r (SectionScale Q e o Z J') ∧
                     ∀ D', PowerSpace Q e o K r D' →
                       ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                         AreaOutput Q e o f D' x p) ↔
                         Equivalent D' (SectionScale Q e o Z J')) ∧
                       ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                         AreaOutput Q e o f D' x p) →
                         ∀ c, CyclicMean Q e o t x y z D' c ↔ SameRow Q c Z)
               let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
                 ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
                   AreaOutput Q e o f (SectionScale Q e o d J') x p
               let turn := fun (d : X) (H' : X → X → Prop) =>
                 PowerSpace Q e o K r (SectionScale Q e o d H') ∧
                   (∀ a u s, AreaOutput Q e o f (SectionScale Q e o d H') a u → AreaOutput Q e o f (SectionScale Q e o d H') u s → IntrinsicSum Q a s o) ∧
                   ∀ x y z u v, AreaOutput Q e o f (SectionScale Q e o d H') x y →
                     AreaOutput Q e o f (SectionScale Q e o d H') y z →
                     AreaOutput Q e o f (SectionScale Q e o d H') z u →
                     AreaOutput Q e o f (SectionScale Q e o d H') u v →
                     SameRow Q v x ∧ (SameRow Q z x ↔ SameRow Q x o)
               let maps := fun (d : X) (H' : X → X → Prop) => AreaOutput Q e o f (SectionScale Q e o d H')
               let axis := fun (d : X) (H' I' J' : X → X → Prop) =>
                 TableAction K (maps d H') ∧ TableAction L (maps d H') ∧
                 PlaneDet Q e o f (maps d H') e ∧
                 (∀ x y u v a, maps d H' x u → maps d H' y v → wa Q e f o x y a → wa Q e f o u v a) ∧
                 MotionGain Q e o (maps d H') H' e ∧ MotionGain Q e o (maps d H') I' g ∧
                 MotionGain Q e o (maps d H') J' g
               let mix := fun (s : X) (H' : X → X → Prop) =>
                 (∀ u v, maps s H' e u → maps s H' f v →
                   F' u s ∧ ∃ i j k, G' u i ∧ F' v j ∧ G' v k ∧ IntrinsicSum Q s k o ∧
                     am_star Q e o s k ∧ am_mul Q e o k k l ∧
                     NormAt Q e o k d ∧ NormAt Q e o i p ∧ NormAt Q e o j p) ∧
                 (¬ ∃ a, MotionGain Q e o (maps s H') F' a) ∧
                 (¬ ∃ b, MotionGain Q e o (maps s H') G' b)
               ∀ H' I' J', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
                 SectionMove T' H' H' → PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
                 SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
                 (CyclicAxis Q e o r t K x y z R' T' H' ↔
                   ∃ D', PowerSpace Q e o K r D' ∧
                     ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
                       AreaOutput Q e o f D' x p) ∧
                 (CyclicAxis Q e o r t K x y z R' T' H' →
                   law H' I' J' ∧ law I' J' H' ∧ law J' H' I' ∧
                   ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
                     turn s H' ∧ turn s I' ∧ turn s J' ∧
                     returns s H' I' J' ∧ returns s I' J' H' ∧ returns s J' H' I' ∧
                     am_mul Q e o s s l ∧ NormAt Q e o s d ∧
                     mix s H' ∧ mix s I' ∧ mix s J' ∧
                     axis s H' I' J' ∧ axis s I' J' H' ∧ axis s J' H' I' ∧
                     (∀ D A B C, (∃ U', TableAction K U' ∧ TableAction L U' ∧ PlaneDet Q e o f U' D ∧
                       MotionGain Q e o U' H' A ∧ MotionGain Q e o U' I' B ∧ MotionGain Q e o U' J' C) ↔
                       NormAt Q e o D e ∧ ∃ a b c, am_mul Q e o D a A ∧ am_mul Q e o D b B ∧
                       am_mul Q e o D c C ∧ am_mul Q e o a a e ∧ am_mul Q e o b b e ∧ am_mul Q e o a b c) ∧
                     ∀ c, Aligned Q e c → ¬ SameRow Q c o →
                       (returns c H' I' J' ↔ SameRow Q c s) ∧
                       (returns c I' J' H' ↔ SameRow Q c s) ∧ (returns c J' H' I' ↔ SameRow Q c s)))) ∧
            (∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
              ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
              CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
              PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
              PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
              U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
              (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') ∧
              ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
                (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
                  FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V')) ∧
            (∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
            (∀ Z', ReverseReading K L Z' → (∀ x y, Z' x y → K x y e ∧ L x y e) → Z' e f →
              PartnerRead Q e o Z' H' (SectionScale Q e o g H')) ∧
            ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
              SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
              Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o t B') ∧
              (∃ V', SplitMotion Q K I' V') ∧ (∃ W', SplitMotion Q K J' W') ∧
              (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
                (∀ x, SectionAdd Q (SectionScale Q e o a H')
                  (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J')) x o) →
                SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) ∧
              ColumnPair Q e o K r H' I' o ∧ ColumnPair Q e o K r I' J' o ∧
              ColumnPair Q e o K r J' H' o ∧ ColumnPair Q e o K r I' H' o ∧
              ColumnPair Q e o K r J' I' o ∧ ColumnPair Q e o K r H' J' o ∧
              ∃ l, am_mul Q e o r l e ∧ ¬ SameRow Q l o ∧
                ColumnPair Q e o K r H' H' l ∧ ColumnPair Q e o K r I' I' l ∧
                ColumnPair Q e o K r J' J' l)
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
    particle_turns_frame w kc lp two three four neg opp ph bz norm tp tl rl gap roots td dp dl aa bb mg mm nn mn me ne dist⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseLength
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

/-- Reversal of sign has no effect on the measured norm. -/
theorem particle_rephase_negative (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o) (ab : IntrinsicSum Q a b o)
    (na : NormAt Q e o a d) : NormAt Q e o b d := by
  obtain ⟨u,au,du⟩ := na
  have gb := sign_mul w neg ab
  obtain ⟨k,bk⟩ := scalar_norm w (am_closed w gb (am_star_axis w au))
  have ek := norm_mul w ⟨g,an_self w neg,sign_unit w neg⟩ ⟨u,au,du⟩ gb bk
  have kd := am_congr w ek am_one_left am_refl am_refl
  obtain ⟨l,bl,mul⟩ := bk
  exact ⟨l,bl,am_move w mul am_refl am_refl kd⟩


/-- In a unit frame, equal and opposite diagonal coordinates imply
    equality of the two remaining norms. Read the latter as signed areas. -/
theorem particle_rephase_length (w : rw_marked Q e o f M D₀ P)
    (neg : IntrinsicSum Q e g o)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (uf : wa Q e f o u f a) (ve : wa Q e f o v e a)
    (ue : wa Q e f o u e i) (vf : wa Q e f o v f k) :
    ∃ p, NormAt Q e o i p ∧ NormAt Q e o k p := by
  have basis := particle_primitive_basis w
  have swapped : PlaneFrame Q e o e f e :=
    ⟨basis.1,basis.2.2.1,basis.2.1,ap_swap w basis.2.2.2 am_star_zero⟩
  obtain ⟨d,ad⟩ := scalar_norm w (wa_aligned w uf)
  obtain ⟨b,ab,_⟩ := (an_group w).inverse a
  obtain ⟨j,ij,_⟩ := (an_group w).inverse i
  obtain ⟨p,dp⟩ := (an_group w).reversible.onto d e
  have jp := particle_turns_complement w basis dp uu (wa_read w uf)
    (wa_other w (wa_flip w ue ij)) ad
  exact ⟨p,particle_rephase_negative w neg (an_swap w ij) jp,
    particle_turns_complement w swapped dp vv (wa_other w (wa_flip w ve ab))
      (wa_read w vf) (particle_rephase_negative w neg ab ad)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseBalance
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

theorem particle_rephase_cancel (w : rw_marked Q e o f M D₀ P)
    (ri : Aligned Q e i) (rk : Aligned Q e k)
    (ns : ¬ SameRow Q s o) (si : am_mul Q e o s i a) (sk : am_mul Q e o s k b)
    (ap : NormAt Q e o a p) (bp : NormAt Q e o b p) :
    ∃ p, NormAt Q e o i p ∧ NormAt Q e o k p := by
  obtain ⟨n,sn⟩ := scalar_norm w (ad_axis w si)
  obtain ⟨u,iu⟩ := scalar_norm w ri
  obtain ⟨v,kv⟩ := scalar_norm w rk
  have nn : ¬ SameRow Q n o := fun h => ns ((norm_zero w sn).mp h)
  have vu := (am_cancel w nn (norm_mul w sn kv sk bp) (norm_mul w sn iu si ap)).mpr am_refl
  obtain ⟨c,kc,mul⟩ := kv
  exact ⟨u,iu,c,kc,am_move w mul am_refl am_refl vu⟩


/-- Any live rescaling giving a compact action forces the endpoint
    norms to agree. Neither mean nor exchange nor closure is needed. -/
theorem particle_rephase_balance (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (ei : H' e i) (fk : H' f k)
    (act : ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))) :
    ∃ p, NormAt Q e o i p ∧ NormAt Q e o k p := by
  obtain ⟨s,rs,ns,ck⟩ := act
  have basis := particle_primitive_basis w
  have ps := (particle_power_space w kc lp r).2.1.1 s _ rs ph
  obtain ⟨u,eu⟩ := ck.total e
  obtain ⟨v,fv⟩ := ck.total f
  obtain ⟨a,si,_⟩ := am_total w rs i
  obtain ⟨b,sk,_⟩ := am_total w rs k
  obtain ⟨_,ra,ue⟩ := particle_closure_diagonal w kc two three ps eu ⟨i,ei,si⟩
  obtain ⟨_,rb,vf⟩ := particle_closure_diagonal w kc two three ps fv ⟨k,fk,sk⟩
  obtain ⟨_,uf⟩ := wa_total w u f
  have ve := particle_closure_polar w kc two three ps eu fv uf
  have uu := (hs_action_linear w kc lp ck).1 eu eu basis.2.1
  have vv := (hs_action_linear w kc lp ck).1 fv fv basis.2.2.1
  obtain ⟨_,left,right⟩ := particle_rephase_length w neg uu vv uf ve ue vf
  have ri := particle_section_aligned w kc ph.1 ei
  have rk := particle_section_aligned w kc ph.1 fk
  obtain ⟨_,na,nb⟩ := particle_rephase_cancel w (am_closed w si ri) (am_closed w sk rk)
    (ri_two_live w two) ra rb left right
  exact particle_rephase_cancel w ri rk ns si sk na nb

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephasePhase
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

/-- A scalar of unit norm has a square root of unit norm. -/
theorem particle_rephase_root (w : rw_marked Q e o f M D₀ P)
    (norm : NormAt Q e o m e) :
    ∃ a, NormAt Q e o a e ∧ am_mul Q e o a a m := by
  obtain ⟨n,mn,unit⟩ := norm
  obtain ⟨a,ra,aa⟩ := rr_root w (ad_axis w unit)
  obtain ⟨b,_,ab,_⟩ := am_star_total w ra
  obtain ⟨p,prod,_⟩ := am_total w ra b
  have pp := rr_square_product w aa (rr_square_star w aa ab mn) prod unit
  have ep := (an_order_two w pp).resolve_right
    (fun neg => am_one_live w (ro_proper w (ro_unit w).1 (rr_norm w ab prod) neg).1)
  exact ⟨a,⟨b,ab,am_move w prod am_refl am_refl (am_rev ep)⟩,aa⟩


/-- Equal norms give a phase taking the first entry to the second.
    Both entries may be zero. -/
theorem particle_rephase_ratio (w : rw_marked Q e o f M D₀ P)
    (ip : NormAt Q e o i p) (kp : NormAt Q e o k p) :
    ∃ a, NormAt Q e o a e ∧ am_mul Q e o a i k := by
  rcases hs_row_cases w i o with h|h
  · have ko := (norm_zero w kp).mp ((norm_zero w ip).mpr h)
    exact ⟨e,⟨e,am_star_one,am_one_left⟩,am_move w am_one_left am_refl am_refl (am_trans h (am_rev ko))⟩
  have np : ¬ SameRow Q p o := fun po => h ((norm_zero w ip).mp po)
  have ri : Aligned Q e i := by
    obtain ⟨_,star,_⟩ := ip
    exact am_star_axis w star
  have rk : Aligned Q e k := by
    obtain ⟨_,star,_⟩ := kp
    exact am_star_axis w star
  obtain ⟨a,ai⟩ := ap_divide w ri rk h
  obtain ⟨d,ad⟩ := scalar_norm w (ad_axis w ai)
  have dp := norm_mul w ad ip ai kp
  have rp : Aligned Q e p := by
    obtain ⟨_,star,prod⟩ := ip
    exact am_closed w prod (am_star_axis w (am_star_rev w star))
  have de := (am_cancel w np (aq_comm w dp rp) (am_one_right w rp)).mpr am_refl
  obtain ⟨b,ab,prod⟩ := ad
  exact ⟨a,⟨b,ab,am_move w prod am_refl am_refl de⟩,ai⟩


/-- Opposite phases on the two squared terms bring the endpoint
    values to a common row. -/
theorem particle_rephase_half (w : rw_marked Q e o f M D₀ P)
    (ip : NormAt Q e o i p) (kp : NormAt Q e o k p) :
    ∃ m n c, am_star Q e o m n ∧ am_mul Q e o m n e ∧
      am_mul Q e o m i c ∧ am_mul Q e o n k c := by
  obtain ⟨d,nd,di⟩ := particle_rephase_ratio w ip kp
  obtain ⟨m,⟨n,mn,unit⟩,mm⟩ := particle_rephase_root w nd
  obtain ⟨c,mi,_⟩ := am_total w (ad_axis w mm) i
  have mc := particle_reassociate w mm mi di
  exact ⟨m,n,c,mn,unit,mi,particle_reassociate w (am_reverse w unit) mc am_one_left⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseMotion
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

/-- The two readings already resolve the pairing. Rescale them by
    inverse unit phases and compare the resolutions to obtain a
    shared motion, with no change to the mixed product. -/
theorem particle_rephase_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (mn : am_star Q e o m n) (unit : am_mul Q e o m n e) :
    ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      am_mul Q e o a a m ∧ am_mul Q e o b b n ∧
      TableAction K U' ∧ TableAction L U' ∧
      MotionGain Q e o U' F' a ∧ MotionGain Q e o U' G' b := by
  obtain ⟨a,⟨b,star,ab⟩,aa⟩ := particle_rephase_root w (m:=m) ⟨n,mn,unit⟩
  obtain ⟨A',B',scaled,fa,gb⟩ := particle_factor_scale w kc lp two three pair
    (a:=a) (b:=b) ⟨b,star,ab⟩ ⟨a,am_star_rev w star,am_reverse w ab⟩
  obtain ⟨U',ck,cl,graph,_⟩ := particle_square_motion w kc lp scaled pair
  exact ⟨a,b,U',star,ab,aa,rr_square_star w aa star mn,ck,cl,
    fun x y i j xy fi fj => fa x i j fi (((graph x y).mp xy j).1.mpr fj),
    fun x y i j xy gi gj => gb x i j gi (((graph x y).mp xy j).2.mpr gj)⟩


/-- The inverse action exchanges the two scalar gains. -/
theorem particle_rephase_reverse (w : rw_marked Q e o f M D₀ P)
    (ab : am_mul Q e o a b e) (fu : MotionGain Q e o U' F' a) :
    MotionGain Q e o (Reverse U') F' b :=
  fun x y i j xy xi yj => particle_reassociate w (am_reverse w ab)
    (fu y x j i xy yj xi) am_one_left

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseFit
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

/-- On pulling back along a diagonal motion, the mixed coefficient
    is unchanged. The other two acquire the squared gains. -/
theorem particle_rephase_fit (w : rw_marked Q e o f M D₀ P)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (ck : TableAction K U')
    (ab : am_mul Q e o a b e)
    (fu : MotionGain Q e o U' F' a) (gu : MotionGain Q e o U' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mi : am_mul Q e o m i p) (nk : am_mul Q e o n k q)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (move : SectionMove U' A' H') :
    PlaneFit Q e o A' (BlockTwo Q e o f) p j q o := by
  rintro x A B C D ⟨u,v,_,_,_,_,⟨ru,rv,_,vf,sum⟩,⟨uu,uv,vv,_⟩,dz⟩
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨h,ye,_⟩ := ap_total w y e
  obtain ⟨l,yf,_⟩ := ap_total w y f
  obtain ⟨xe,xf⟩ := ap_coordinates w sum vf ru
  have au := fu x y u h xy ((first x u).mpr xe) ((first y h).mpr ye)
  have bv := gu x y v l xy ((second x v).mpr xf) ((second y l).mpr yf)
  obtain ⟨L₁,mA,_⟩ := am_total w (ad_axis w mi) A
  obtain ⟨L₂,nC,_⟩ := am_total w (ad_axis w nk) C
  have block := particle_tripod_block w ye yf (aq_quad w aa uu au au mA)
    (aq_quad w ab uv au bv am_one_left) (aq_quad w bb vv bv bv nC)
  obtain ⟨z,yz,t₁,t₂,t₃,t₄,r₁,r₂,li,bj,lk,zero,h₁,h₂,h₃⟩ := fit y L₁ B L₂ o block
  have Ap := particle_reassociate w (aq_comm w mA (am_closed w uu ru)) mi li
  have Cq := particle_reassociate w (aq_comm w nC (am_closed w vv rv)) nk lk
  exact ⟨z,(move xy z).mpr yz,t₁,t₂,t₃,t₄,r₁,r₂,Ap,bj,Cq,
    am_move w zero (am_rev dz) am_refl am_refl,h₁,h₂,h₃⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseCarry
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

/-- The same signed area comparison transports a three-map
    multiplication equation in either direction. -/
theorem particle_rephase_carry (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K U')
    (area : ∀ x y u v a, U' x u → U' y v → wa Q e f o x y a → wa Q e f o u v a)
    (ah : SectionMove U' A' H') (bi : SectionMove U' B' I') (cj : SectionMove U' C' J')
    (rule : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f J' x p) :
    ∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
      AreaOutput Q e o f C' x p := by
  intro x u p xu up
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨v,uv⟩ := ck.total u
  obtain ⟨q,pq⟩ := ck.total p
  have rev := hs_action_reverse ck
  have inv : ∀ x y, U' x y ↔ Reverse U' y x := fun _ _ => Iff.rfl
  have yv := particle_closure_move w kc lp ck rev inv area bi xy uv xu
  have vq := particle_closure_move w kc lp ck rev inv area ah uv pq up
  have back : ∀ x y u v a, Reverse U' x u → Reverse U' y v → wa Q e f o x y a → wa Q e f o u v a := by
    intro i j m n a im jn ij
    obtain ⟨b,mn⟩ := wa_total w m n
    exact wa_compat w mn am_refl am_refl (wa_unique w (area m n i j b im jn mn) ij)
  have jc : SectionMove (Reverse U') J' C' := fun {_ _} vu a => (cj vu a).symm
  exact particle_closure_move w kc lp rev ck (fun _ _ => Iff.rfl) back jc xy pq (rule y v q yv vq)


theorem particle_rephase_closed (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K U') (cl : TableAction L U')
    (area : ∀ x y u v a, U' x u → U' y v → wa Q e f o x y a → wa Q e f o u v a)
    (ah : SectionMove U' A' H') (bi : SectionMove U' B' I')
    (closed : ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) :
    ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
        AreaOutput Q e o f D' x p := by
  obtain ⟨D',pd,rule⟩ := closed
  obtain ⟨C',pc,pull⟩ := particle_space_pull (particle_power_space w kc lp r) ck cl pd
  have cd : SectionMove U' C' D' := fun {_ _} xy z => pull _ _ z xy
  exact ⟨C',pc,particle_rephase_carry w kc lp ck area ah bi cd rule⟩


theorem particle_rephase_action (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K U')
    (area : ∀ x y u v a, U' x u → U' y v → wa Q e f o x y a → wa Q e f o u v a)
    (pa : PowerSpace Q e o K r A') (ah : SectionMove U' A' H') (rs : Aligned Q e s)
    (act : TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))) :
    TableAction K (AreaOutput Q e o f (SectionScale Q e o s A')) ∧
    TableAction L (AreaOutput Q e o f (SectionScale Q e o s A')) := by
  have psa := (particle_power_space w kc lp r).2.1.1 s _ rs pa
  exact particle_turns_cycle w kc lp two three ck (hs_action_reverse ck)
    (fun _ _ => Iff.rfl) area psa
    (section_scale (F:=A') (G:=H') (R:=U') (a:=s) ah) act

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseCommute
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

theorem particle_rephase_corner (w : rw_marked Q e o f M D₀ P)
    (fr : MotionGain Q e o R' F' a) (fu : MotionGain Q e o U' F' c)
    (xy : R' x y) (xz : U' x z) (yu : U' y u) (zv : R' z v)
    (xi : F' x i) (yj : F' y j) (zk : F' z k) (ul : F' u l) (vp : F' v p) :
    SameRow Q l p := by
  have ai := fr x y i j xy xi yj
  have ci := fu x z i k xz xi zk
  have cj := fu y u j l yu yj ul
  exact am_congr w (raq_cross w ci ai cj) (fr z v k p zv zk vp) am_refl am_refl


/-- The complementary motion and the change of phases commute on
    rows because both act by scalar gains on the same two readings. -/
theorem particle_rephase_commute (w : rw_marked Q e o f M D₀ P)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fu : MotionGain Q e o U' F' c) (gu : MotionGain Q e o U' G' d)
    (xy : R' x y) (xz : U' x z) (yu : U' y u) (zv : R' z v) :
    SameRow Q u v := by
  obtain ⟨_,xi⟩ := pair.1.1 x
  obtain ⟨_,yj⟩ := pair.1.1 y
  obtain ⟨_,zk⟩ := pair.1.1 z
  obtain ⟨_,ul⟩ := pair.1.1 u
  obtain ⟨_,vp⟩ := pair.1.1 v
  obtain ⟨_,xi'⟩ := pair.2.1.1 x
  obtain ⟨_,yj'⟩ := pair.2.1.1 y
  obtain ⟨_,zk'⟩ := pair.2.1.1 z
  obtain ⟨_,ul'⟩ := pair.2.1.1 u
  obtain ⟨_,vp'⟩ := pair.2.1.1 v
  have eq := particle_rephase_corner w fr fu xy xz yu zv xi yj zk ul vp
  have eq' := particle_rephase_corner w gr gu xy xz yu zv xi' yj' zk' ul' vp'
  exact frame_separates w (particle_primitive_basis w)
    (ap_compat w ((first u _).mp ul) am_refl am_refl eq) ((first v _).mp vp)
    (ap_compat w ((second u _).mp ul') am_refl am_refl eq') ((second v _).mp vp')


theorem particle_rephase_neighbor (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fu : MotionGain Q e o U' F' c) (gu : MotionGain Q e o U' G' d)
    (kr : TableAction K R') (ku : TableAction K U')
    (ph : PowerSpace Q e o K r H')
    (ah : SectionMove U' A' H') (bi : SectionMove U' B' I')
    (ih : SectionMove R' I' H') :
    SectionMove R' B' A' := by
  intro x y xy l
  obtain ⟨z,xz⟩ := ku.total x
  obtain ⟨u,yu⟩ := ku.total y
  obtain ⟨v,zv⟩ := kr.total z
  have uv := particle_rephase_commute w pair first second fr gr fu gu xy xz yu zv
  have eq : H' v l ↔ H' u l :=
    ⟨fun hit => particle_partner_input w kc ph.1 hit (am_rev uv),
      fun hit => particle_partner_input w kc ph.1 hit uv⟩
  exact (bi xz l).trans ((ih zv l).trans (eq.trans (ah yu l).symm))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseProduct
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

/-- The complete test for a quadratic product is preserved on
    pulling back both factors by the same change of phases. -/
theorem particle_rephase_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (ku : TableAction K U') (lu : TableAction L U') (cd : am_mul Q e o c d e)
    (fu : MotionGain Q e o U' F' c) (gu : MotionGain Q e o U' G' d)
    (ph : PowerSpace Q e o K r H') (ah : SectionMove U' A' H')
    (closed : ∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) :
    ∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' A' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f A' u p →
        AreaOutput Q e o f D' x p := by
  obtain ⟨I',pi,ih,test⟩ := closed
  obtain ⟨B',pb,move⟩ := particle_space_pull (particle_power_space w kc lp r) ku lu pi
  have bi : SectionMove U' B' I' := fun {_ _} xy z => move _ _ z xy
  have ba : SectionMove R' B' A' :=
    particle_rephase_neighbor w kc pair first second fr gr fu gu kr ku ph ah bi ih
  have area : ∀ x y u v d, U' x u → U' y v → wa Q e f o x y d → wa Q e f o u v d :=
    fun _ _ _ _ _ => particle_closure_area w first second fu gu cd
  exact ⟨B',pb,ba,particle_rephase_closed w kc lp ku lu area ah bi test⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseAlign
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

/-- Read arbitrary endpoints while the cyclic mean fixes the
    mixed coefficient. The two pure coefficients remain independent. -/
theorem particle_rephase_form (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e) :
    ∃ i k, Aligned Q e i ∧ Aligned Q e k ∧ PlaneFit Q e o H' (BlockTwo Q e o f) i e k o := by
  obtain ⟨i,j,k,ri,rj,rk,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  have ej := (mixed H' i j k ph ri rj rk fit e).mp unit
  refine ⟨i,k,ri,rk,?_⟩
  intro u A B C D block
  obtain ⟨_,hit,blend⟩ := fit u A B C D block
  exact ⟨_,hit,particle_blend_move w blend ⟨am_refl,am_rev ej,am_refl,am_refl⟩⟩


/-- A rescaled action balances the two endpoint norms. Take the
    change of phases furnished by that equality. It leaves the mean
    and composition test intact and recovers exchange in this frame. -/
theorem particle_rephase_align (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (swap : ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (select : ∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      SectionMove T' H' H' → (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) →
      CyclicAxis Q e o r t K x y z R' T' H')
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e)
    (test : (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) :
    ∃ A' m n i k c, CyclicAxis Q e o r t K x y z R' T' A' ∧ A' e c ∧
      H' e i ∧ H' f k ∧ am_star Q e o m n ∧ am_mul Q e o m n e ∧
      am_mul Q e o m i c ∧ am_mul Q e o n k c := by
  obtain ⟨i,k,ri,rk,fit⟩ := particle_rephase_form w kc two three mixed ph unit
  obtain ⟨ei,fk⟩ := particle_tripod_ends w kc ph fit
  obtain ⟨_,ip,kp⟩ := particle_rephase_balance w kc lp two three neg ph ei fk test.2
  obtain ⟨m,n,c,mn,prod,mi,nk⟩ := particle_rephase_half w ip kp
  obtain ⟨u,v,U',_,uv,uu,vv,ku,lu,fu,gu⟩ := particle_rephase_motion w kc lp two three pair mn prod
  obtain ⟨A',pa,move⟩ := particle_space_pull (particle_power_space w kc lp r) ku lu ph
  have ah : SectionMove U' A' H' := fun {_ _} xy z => move _ _ z xy
  have adjusted := particle_rephase_fit w first second ku uv fu gu uu vv mi nk fit ah
  have rc := am_closed w mi ri
  have one := (mixed A' c e c pa rc am_unit rc adjusted e).mpr am_refl
  have fixed : SectionMove T' A' A' := particle_tripod_exchange w kc two three first second swap pa rc adjusted
  have closed := particle_rephase_product w kc lp pair first second kr fr gr ku lu uv fu gu ph ah test.1
  exact ⟨A',m,n,i,k,c,select A' pa one fixed closed,(particle_tripod_ends w kc pa adjusted).1,
    ei,fk,mn,prod,mi,nk⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseEndpoints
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

/-- Transfer the skew and half-norm relations from the aligned
    reading to the original two endpoints. -/
theorem particle_rephase_endpoints (w : rw_marked Q e o f M D₀ P)
    (mn : am_star Q e o m n) (prod : am_mul Q e o m n e)
    (mi : am_mul Q e o m i c) (nk : am_mul Q e o n k c)
    (good : ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e) :
    ∃ u p, am_star Q e o i u ∧ IntrinsicSum Q u k o ∧
      am_mul Q e o i u p ∧ am_mul Q e o r p e := by
  obtain ⟨b,p,cb,opp,cp,rp⟩ := good
  have nc := particle_reassociate w (am_reverse w prod) mi am_one_left
  have mc := particle_reassociate w prod nk am_one_left
  obtain ⟨u,mb,_⟩ := am_total w (ad_axis w prod) b
  exact ⟨u,p,ac_star_product w (am_star_rev w mn) cb nc mb,
    ag_distrib w (an_swap w opp) mb mc (am_zero_right w (ad_axis w prod)),
    aq_quad w (am_reverse w prod) cp nc mb am_one_left,rp⟩


/-- Conversely a single value of norm one half fixes a unique
    relative phase from any selected symmetric seed. Conjugacy
    then forces the other endpoint to follow the inverse phase. -/
theorem particle_rephase_match (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r)
    (good : ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e)
    (hit : ∃ u p, am_star Q e o i u ∧ IntrinsicSum Q u k o ∧
      am_mul Q e o i u p ∧ am_mul Q e o r p e) :
    ∃ m n, am_star Q e o m n ∧ am_mul Q e o m n e ∧ am_mul Q e o m c i ∧
      am_mul Q e o n c k ∧ ∀ a, am_mul Q e o a c i → SameRow Q a m := by
  obtain ⟨b,p,cb,opp,cp,rp⟩ := good
  obtain ⟨u,q,iu,uk,iq,rq⟩ := hit
  have qp := (am_cancel w (ri_two_live w two) rq rp).mpr am_refl
  obtain ⟨m,⟨n,mn,prod⟩,mc⟩ := particle_rephase_ratio w
    (i:=c) (k:=i) ⟨b,cb,cp⟩ ⟨u,iu,am_move w iq am_refl am_refl qp⟩
  obtain ⟨v,nb,_⟩ := am_total w (ad_axis w (am_reverse w prod)) b
  have vu := am_star_congr w (ac_star_product w mn cb mc nb) iu am_refl
  have nu := am_move w nb am_refl am_refl vu
  obtain ⟨z,nc,_⟩ := am_total w (ad_axis w nu) c
  have uz := ag_distrib w (an_swap w opp) nu nc (am_zero_right w (ad_axis w nu))
  have live : ¬ SameRow Q c o :=
    fun co => am_one_live w ((am_zero w rp).mpr (.inr ((am_zero w cp).mpr (.inl co))))
  exact ⟨m,n,mn,prod,mc,am_move w nc am_refl am_refl (an_unique w uz uk),
    fun _ ac => particle_action_cancel w live ac mc⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephasePresent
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

/-- The two measurements at the frame points suffice to move from
    any selected symmetric seed to the entire original quadratic.
    The resulting comparison holds on all inputs. -/
theorem particle_rephase_present (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ef : T' e f)
    (roots : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
      (∀ c, H' e c → ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e) ∧
      (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) )
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e)
    (ends : ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) :
    ∀ C', CyclicAxis Q e o r t K x y z R' T' C' → ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C' := by
  intro C' chosen
  obtain ⟨i,k,u,n,ei,fk,iu,uk,ip,rp⟩ := ends
  obtain ⟨c,rc,seed⟩ := particle_tripod_form w kc two three mixed ef chosen.1 chosen.2.1 chosen.2.2.1
  have ec := (particle_tripod_ends w kc chosen.1 seed).1
  obtain ⟨l,j,star,prod,lc,jc,_⟩ := particle_rephase_match w two ((roots C' chosen).1 c ec)
    (i:=i) (k:=k) ⟨u,n,iu,uk,ip,rp⟩
  obtain ⟨a,b,U',ab,one,aa,bb,ku,lu,fu,gu⟩ := particle_rephase_motion w kc lp two three pair star prod
  obtain ⟨A',pa,pull⟩ := particle_space_pull (particle_power_space w kc lp r) ku lu chosen.1
  have move : SectionMove U' A' C' := fun {_ _} xy z => pull _ _ z xy
  have other := particle_rephase_fit w first second ku one fu gu aa bb lc jc seed move
  obtain ⟨_,_,_,_,fit⟩ := particle_rephase_form w kc two three mixed ph unit
  obtain ⟨he,hf⟩ := particle_tripod_ends w kc ph fit
  have eq := particle_fit_same w kc two three _ (particle_block_two w two).1 ph.1 pa.1 fit other
    ⟨particle_section_single w kc two three ph.1 he ei,am_refl,
      particle_section_single w kc two three ph.1 hf fk,am_refl⟩
  exact ⟨a,b,U',ab,one,ku,lu,fu,gu,fun {x _} xy z => (eq x z).trans (move xy z)⟩


/-- A presentation by a symmetric seed gives closure and restores
    the very scale determined by the original critical gap. -/
theorem particle_rephase_from_seed (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (roots : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
      (∀ c, H' e c → ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e) ∧
      (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) )
    (ph : PowerSpace Q e o K r H')
    (chosen : CyclicAxis Q e o r t K x y z R' T' C')
    (orbit : ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C') :
    (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) ∧
      TableAction L (AreaOutput Q e o f (SectionScale Q e o s H')) := by
  obtain ⟨c,d,U',_,cd,ku,lu,fu,gu,hc⟩ := orbit
  obtain ⟨_,closed,s,rs,ns,sz,ck⟩ := roots C' chosen
  have area : ∀ x y u v d, U' x u → U' y v → wa Q e f o x y d → wa Q e f o u v d :=
    fun _ _ _ _ _ => particle_closure_area w first second fu gu cd
  exact ⟨particle_rephase_product w kc lp pair first second kr fr gr ku lu cd fu gu chosen.1 hc closed,
    s,rs,ns,sz,particle_rephase_action w kc lp two three ku area ph hc rs ck⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseCompare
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

/-- A single test at the two endpoints, a representation by any
    selected exchange graph, and the two operational comparisons
    all agree. The latter ask for no particular scale or product. -/
theorem particle_rephase_compare (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ef : T' e f) (swap : ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (base : ∃ C', CyclicAxis Q e o r t K x y z R' T' C')
    (select : ∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      SectionMove T' H' H' → (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) →
      CyclicAxis Q e o r t K x y z R' T' H')
    (roots : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
      (∀ c, H' e c → ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e) ∧
      (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) )
    (ph : PowerSpace Q e o K r H') (unit : CyclicMean Q e o t x y z H' e) :
    (((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) ↔ ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) ∧
    (∀ C', CyclicAxis Q e o r t K x y z R' T' C' →
      (((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) ↔ ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C')) ∧
    (((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) → ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) ∧
      TableAction L (AreaOutput Q e o f (SectionScale Q e o s H'))) := by
  have measure : ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) → ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e := by
    intro test
    obtain ⟨A',m,n,i,k,c,axis,ec,ei,fk,mn,prod,mi,nk⟩ :=
      particle_rephase_align w kc lp two three neg pair first second kr fr gr mixed swap select ph unit test
    obtain ⟨u,h,iu,uk,ih,rh⟩ :=
      particle_rephase_endpoints w mn prod mi nk ((roots A' axis).1 c ec)
    exact ⟨i,k,u,h,ei,fk,iu,uk,ih,rh⟩
  have showAll : (∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) → ∀ C', CyclicAxis Q e o r t K x y z R' T' C' → ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C' :=
    particle_rephase_present w kc lp two three pair first second mixed ef roots ph unit
  have back (C' : X → X → Prop) (axis : CyclicAxis Q e o r t K x y z R' T' C')
      (move : ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C') : ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) ∧ (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) ∧
      TableAction L (AreaOutput Q e o f (SectionScale Q e o s H'))) := by
    obtain ⟨closed,s,rs,ns,sz,ck,cl⟩ :=
      particle_rephase_from_seed w kc lp two three pair first second kr fr gr roots ph axis move
    exact ⟨⟨closed,s,rs,ns,ck⟩,s,rs,ns,sz,ck,cl⟩
  obtain ⟨A',axis⟩ := base
  exact ⟨⟨measure,fun hit => (back A' axis (showAll hit A' axis)).1⟩,
    fun C' h => ⟨fun test => showAll (measure test) C' h,fun move => (back C' h move).1⟩,
    fun test => (back A' axis (showAll (measure test) A' axis)).2⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseGraph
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

/-- The first endpoint fixes the opposite endpoint by the adjoint,
    and the mixed coefficient is already the unit. Thus no other
    coefficient can distinguish two passing graphs. -/
theorem particle_rephase_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (test : ∀ H', 𝒮 H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e)
    (h : 𝒮 H') (j : 𝒮 I') (ei : H' e i) (ej : I' e i) :
    Equivalent H' I' := by
  obtain ⟨ph,mh,_,_,_,_,he,hf,ha,hu,_⟩ := (test H').mp h
  obtain ⟨pi,mi,_,_,_,_,ie,fi,ia,iu,_⟩ := (test I').mp j
  have row := am_trans (particle_section_single w kc two three ph.1 he ei)
    (particle_section_single w kc two three pi.1 ej ie)
  have du := am_star_congr w ha ia row
  have opp := an_unique w ((ag_rows w du am_refl am_refl).mp hu) iu
  obtain ⟨_,_,_,_,fh⟩ := particle_rephase_form w kc two three mixed ph mh
  obtain ⟨_,_,_,_,fj⟩ := particle_rephase_form w kc two three mixed pi mi
  obtain ⟨a,b⟩ := particle_tripod_ends w kc ph fh
  obtain ⟨c,d⟩ := particle_tripod_ends w kc pi fj
  exact particle_fit_same w kc two three _ (particle_block_two w two).1 ph.1 pi.1 fh fj
    ⟨am_trans (particle_section_single w kc two three ph.1 a ei)
      (particle_section_single w kc two three pi.1 ej c),am_refl,
      am_trans (particle_section_single w kc two three ph.1 b hf)
        (am_trans opp (particle_section_single w kc two three pi.1 fi d)),am_refl⟩


/-- Every allowed first endpoint is attained, with uniqueness on
    all readings. This is an exact image statement for the test. -/
theorem particle_rephase_graph (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (test : ∀ H', 𝒮 H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) :
    ∀ i, (∃ n, NormAt Q e o i n ∧ am_mul Q e o r n e) ↔
      ∃ H', 𝒮 H' ∧ H' e i ∧ ∀ I', 𝒮 I' → I' e i → Equivalent H' I' := by
  intro i
  constructor
  · rintro ⟨n,⟨u,iu,prod⟩,rn⟩
    obtain ⟨k,uk,_⟩ := (an_group w).inverse u
    have ri := am_star_axis w iu
    have rk := az_diff_axis w (am_star_axis w (am_star_rev w iu)) (am_null w) uk
    obtain ⟨H',span,power,fit⟩ := (particle_block_realize w kc two three).2.1 i e k ri am_unit rk
    have ph : PowerSpace Q e o K r H' := ⟨span,power⟩
    obtain ⟨ei,fk⟩ := particle_tripod_ends w kc ph fit
    have mh := (mixed H' i e k ph ri am_unit rk fit e).mpr am_refl
    have h := (test H').mpr ⟨ph,mh,i,k,u,n,ei,fk,iu,uk,prod,rn⟩
    exact ⟨H',h,ei,fun _ j ej => particle_rephase_unique w kc two three mixed test h j ei ej⟩
  rintro ⟨H',h,ei,_⟩
  obtain ⟨ph,_,_,_,u,n,he,_,hu,_,prod,rn⟩ := (test H').mp h
  have row := particle_section_single w kc two three ph.1 he ei
  exact ⟨n,⟨u,am_star_move w hu row am_refl,am_move w prod row am_refl am_refl⟩,rn⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseUnequal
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

/-- Apply the two distinct critical phases to the same live
    coefficient. Both operational tests can hold while the
    original, unmodified exchange fails. -/
theorem particle_rephase_unequal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (test : ∀ H', 𝒮 H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e)
    (ef : T' e f) (phases : SixthPair Q e o a b)
    (good : ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e) :
    ∃ H' i k, 𝒮 H' ∧ H' e i ∧ H' f k ∧ ¬ SameRow Q i k ∧ ¬ SectionMove T' H' H' := by
  have copy := good
  obtain ⟨u,p,cu,_,cp,rp⟩ := copy
  have live : ¬ SameRow Q c o :=
    fun co => am_one_live w ((am_zero w rp).mpr (.inr ((am_zero w cp).mpr (.inl co))))
  obtain ⟨ab,_,_,apart,_⟩ := particle_factor_six w phases
  have ba := am_reverse w phases.2.2
  obtain ⟨i,ac,_⟩ := am_total w (ad_axis w phases.2.2) c
  obtain ⟨k,bc,_⟩ := am_total w (ad_axis w ba) c
  have diff : ¬ SameRow Q i k :=
    fun eq => apart (particle_action_cancel w live (am_move w ac am_refl am_refl eq) bc)
  have ri := am_closed w ac (am_star_axis w cu)
  have rk := am_closed w bc (am_star_axis w cu)
  obtain ⟨H',span,power,fit⟩ := (particle_block_realize w kc two three).2.1 i e k ri am_unit rk
  have ph : PowerSpace Q e o K r H' := ⟨span,power⟩
  obtain ⟨ei,fk⟩ := particle_tripod_ends w kc ph fit
  have mh := (mixed H' i e k ph ri am_unit rk fit e).mpr am_refl
  obtain ⟨v,h,iv,vk,prod,rh⟩ := particle_rephase_endpoints w (am_star_rev w ab) ba
    (particle_reassociate w ba ac am_one_left)
    (particle_reassociate w phases.2.2 bc am_one_left) good
  exact ⟨H',i,k,(test H').mpr ⟨ph,mh,i,k,v,h,ei,fk,iv,vk,prod,rh⟩,ei,fk,diff,
    fun move => diff (particle_section_single w kc two three ph.1 ((move ef i).mp ei) fk)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseOrder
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

/-- Comparison at a fixed scale goes both ways. The same scalar
    multiplies each section, before and after moving the inputs. -/
theorem particle_rephase_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ku : TableAction K U')
    (area : ∀ x y u v a, U' x u → U' y v → wa Q e f o x y a → wa Q e f o u v a)
    (hc : SectionMove U' H' C') (id' : SectionMove U' I' D') (je : SectionMove U' J' E') (s : X) :
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    returns s H' I' J' ↔ returns s C' D' E' := by
  intro returns
  have back : ∀ x y u v a, Reverse U' x u → Reverse U' y v → wa Q e f o x y a → wa Q e f o u v a := by
    intro i j m n a im jn ij
    obtain ⟨b,mn⟩ := wa_total w m n
    exact wa_compat w mn am_refl am_refl (wa_unique w (area m n i j b im jn mn) ij)
  have ch : SectionMove (Reverse U') C' H' := fun {_ _} vu a => (hc vu a).symm
  have di : SectionMove (Reverse U') D' I' := fun {_ _} vu a => (id' vu a).symm
  have ej : SectionMove (Reverse U') E' J' := fun {_ _} vu a => (je vu a).symm
  constructor
  · exact particle_rephase_carry w kc lp (hs_action_reverse ku) back
      (section_scale (F:=C') (G:=H') (R:=Reverse U') (a:=s) ch)
      (section_scale (F:=D') (G:=I') (R:=Reverse U') (a:=s) di)
      (section_scale (F:=E') (G:=J') (R:=Reverse U') (a:=s) ej)
  exact particle_rephase_carry w kc lp ku area
    (section_scale (F:=H') (G:=C') (R:=U') (a:=s) hc)
    (section_scale (F:=I') (G:=D') (R:=U') (a:=s) id')
    (section_scale (F:=J') (G:=E') (R:=U') (a:=s) je)


theorem particle_rephase_law (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ku : TableAction K U')
    (area : ∀ x y u v a, U' x u → U' y v → wa Q e f o x y a → wa Q e f o u v a)
    (hc : SectionMove U' H' C') (id' : SectionMove U' I' D') (je : SectionMove U' J' E') :
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      ∀ u, Aligned Q e u → ¬ SameRow Q u o →
        (returns u C' D' E' ↔ SameRow Q u s) ∧
        (returns u D' E' C' ↔ SameRow Q u s) ∧
        (returns u E' C' D' ↔ SameRow Q u s)) → ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      ∀ u, Aligned Q e u → ¬ SameRow Q u o →
        (returns u H' I' J' ↔ SameRow Q u s) ∧
        (returns u I' J' H' ↔ SameRow Q u s) ∧
        (returns u J' H' I' ↔ SameRow Q u s) := by
  intro returns
  rintro ⟨s,rs,ns,sz,only⟩
  refine ⟨s,rs,ns,sz,?_⟩
  intro u ru nu
  obtain ⟨a,b,c⟩ := only u ru nu
  exact ⟨(particle_rephase_order w kc lp ku area hc id' je u).trans a,
    (particle_rephase_order w kc lp ku area id' je hc u).trans b,
    (particle_rephase_order w kc lp ku area je hc id' u).trans c⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseCycle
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

/-- Pull an arbitrary neighboring pair back to the symmetric
    representative. The critical gap still fixes the unique live
    scale in all three orders, regardless of the chosen phase. -/
theorem particle_rephase_cycle (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (ph : PowerSpace Q e o K r H')
    (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (chosen : CyclicAxis Q e o r t K x y z R' T' C')
    (orbit : ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C') :
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    (∀ H' I' J', CyclicAxis Q e o r t K x y z R' T' H' →
      PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
      SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      ∀ u, Aligned Q e u → ¬ SameRow Q u o →
        (returns u H' I' J' ↔ SameRow Q u s) ∧
        (returns u I' J' H' ↔ SameRow Q u s) ∧
        (returns u J' H' I' ↔ SameRow Q u s)) →
    ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      ∀ u, Aligned Q e u → ¬ SameRow Q u o →
        (returns u H' I' J' ↔ SameRow Q u s) ∧
        (returns u I' J' H' ↔ SameRow Q u s) ∧
        (returns u J' H' I' ↔ SameRow Q u s) := by
  intro returns old
  obtain ⟨c,d,U',_,cd,ku,lu,fu,gu,hc⟩ := orbit
  have area : ∀ x y u v d, U' x u → U' y v → wa Q e f o x y d → wa Q e f o u v d :=
    fun _ _ _ _ _ => particle_closure_area w first second fu gu cd
  have inv := hs_action_reverse ku
  have rev := hs_action_reverse lu
  have space := particle_power_space w kc lp r
  obtain ⟨D',pd,moveD⟩ := particle_space_pull space inv rev pi
  obtain ⟨E',pe,moveE⟩ := particle_space_pull space inv rev pj
  have ch : SectionMove (Reverse U') C' H' := fun {_ _} vu z => (hc vu z).symm
  have di : SectionMove (Reverse U') D' I' := fun {_ _} xy z => moveD _ _ z xy
  have ej : SectionMove (Reverse U') E' J' := fun {_ _} xy z => moveE _ _ z xy
  have id' : SectionMove U' I' D' := fun {_ _} xy z => (di xy z).symm
  have je : SectionMove U' J' E' := fun {_ _} xy z => (ej xy z).symm
  have fi : MotionGain Q e o (Reverse U') F' d := particle_rephase_reverse w cd fu
  have gi : MotionGain Q e o (Reverse U') G' c := particle_rephase_reverse w (am_reverse w cd) gu
  have dc : SectionMove R' D' C' :=
    particle_rephase_neighbor w kc pair first second fr gr fi gi kr inv ph ch di ih
  have ed : SectionMove R' E' D' :=
    particle_rephase_neighbor w kc pair first second fr gr fi gi kr inv pi di ej ji
  have ce : SectionMove R' C' E' :=
    particle_rephase_neighbor w kc pair first second fr gr fi gi kr inv pj ej ch hj
  exact particle_rephase_law w kc lp ku area hc id' je (old C' D' E' chosen pd pe dc ed ce)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseJoint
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

/-- No exchange requirement occurs in the comparison. Its image
    is a single orbit of diagonal changes of phase. Each first
    endpoint in the measured shell occurs and determines the whole
    graph. The same critical gap governs exact composition. -/
theorem particle_rephase_joint (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (phases : SixthPair Q e o a b)
    (gap : IntrinsicSum Q b Z a) (norm : NormAt Q e o Z t)
    (td : am_mul Q e o t d e) (dp : IntrinsicSum Q d p e) (dl : IntrinsicSum Q d l o)
    (np : ¬ SameRow Q p o)
    (neg : IntrinsicSum Q e g o)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ef : T' e f) (swap : ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (base : ∃ C', CyclicAxis Q e o r t K x y z R' T' C')
    (select : ∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      SectionMove T' H' H' → (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) →
      CyclicAxis Q e o r t K x y z R' T' H')
    (roots : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
      (∀ c, H' e c → ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e) ∧
      (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) ) :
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
    (∀ H' I' J', CyclicAxis Q e o r t K x y z R' T' H' →
      PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
      SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      ∀ u, Aligned Q e u → ¬ SameRow Q u o →
        (returns u H' I' J' ↔ SameRow Q u s) ∧
        (returns u I' J' H' ↔ SameRow Q u s) ∧
        (returns u J' H' I' ↔ SameRow Q u s)) →
    (∀ H', passes H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) ∧
    (∀ i, (∃ n, NormAt Q e o i n ∧ am_mul Q e o r n e) ↔
      ∃ H', passes H' ∧ H' e i ∧ ∀ I', passes I' → I' e i → Equivalent H' I') ∧
    (∃ H' i k, passes H' ∧ H' e i ∧ H' f k ∧ ¬ SameRow Q i k ∧ ¬ SectionMove T' H' H') ∧
    (∀ H' C', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      CyclicAxis Q e o r t K x y z R' T' C' →
      (passes H' ↔ ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C')) ∧
    (∀ H', passes H' →
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (maps s H') ∧ TableAction L (maps s H') ∧
        am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s H' ∧
        ∀ I' J', PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
      SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
          ∀ u, Aligned Q e u → ¬ SameRow Q u o →
            (returns u H' I' J' ↔ SameRow Q u s) ∧
            (returns u I' J' H' ↔ SameRow Q u s) ∧
            (returns u J' H' I' ↔ SameRow Q u s)) := by
  intro passes maps mix returns old
  have compare : ∀ {H'}, PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      ((((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) ↔ ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) ∧
    (∀ C', CyclicAxis Q e o r t K x y z R' T' C' →
      (((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) ↔ ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C')) ∧
    (((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
    (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')))) → ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H')) ∧
      TableAction L (AreaOutput Q e o f (SectionScale Q e o s H')))) :=
    fun {_} ph unit => particle_rephase_compare w kc lp two three neg pair first second kr fr gr
      mixed ef swap base select roots ph unit
  have test : ∀ H', passes H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
      IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e := by
    intro H'
    exact ⟨fun h => ⟨h.1,h.2.1,(compare h.1 h.2.1).1.mp h.2.2⟩,
      fun h => ⟨h.1,h.2.1,(compare h.1 h.2.1).1.mpr h.2.2⟩⟩
  obtain ⟨A',axis⟩ := base
  obtain ⟨c,ec⟩ := (particle_span w kc two three axis.1.1 e).1
  have good := (roots A' axis).1 c ec
  refine ⟨test,particle_rephase_graph w kc two three mixed test,
    particle_rephase_unequal w kc two three mixed test ef phases good,?_,?_⟩
  · intro H' C' ph unit chosen
    have iff := (compare ph unit).2.1 C' chosen
    exact ⟨fun h => iff.mp h.2.2,fun move => ⟨ph,unit,iff.mpr move⟩⟩
  intro H' hit
  obtain ⟨ph,unit,checked⟩ := hit
  have cmp := compare ph unit
  obtain ⟨s,rs,ns,sz,ku,lu⟩ := cmp.2.2 checked
  have ss := particle_turns_signed w phases gap norm sz td dl
  have sd := particle_turns_norm w norm sz td
  have ps := (particle_power_space w kc lp r).2.1.1 s _ rs ph
  refine ⟨s,rs,ns,sz,ku,lu,ss,sd,particle_turns_mix w kc lp two three neg first second mixed
    ph unit rs ps sd dp ns dl ss np ku,?_⟩
  intro I' J' pi pj ih ji hj u ru nu
  have orbit := (cmp.2.1 A' axis).mp checked
  obtain ⟨v,_,_,vz,only⟩ := particle_rephase_cycle w kc lp pair first second kr fr gr
    ph pi pj ih ji hj axis orbit old
  have live : ¬ SameRow Q Z o := fun h => am_one_live w ((am_zero w sz).mpr (.inr h))
  have vs := particle_action_cancel w live vz sz
  have eq : SameRow Q u v ↔ SameRow Q u s :=
    ⟨fun h => am_trans h vs,fun h => am_trans h (am_rev vs)⟩
  obtain ⟨a,b,c⟩ := only u ru nu
  exact ⟨a.trans eq,b.trans eq,c.trans eq⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseFrame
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

/-- Obtain every intermediate premise from the earlier results in this frame. -/
theorem particle_rephase_frame (w : rw_marked Q e o f M D₀ P)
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
      let exchange := fun T' : X → X → Prop =>
        TableAction K T' ∧ TableAction L T' ∧ T' e f ∧ T' f e ∧
        ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)
      (∃ T', exchange T') ∧ ∀ T', exchange T' →
        (∀ H' a, PowerSpace Q e o K r H' → ∃ p, AreaOutput Q e o f H' a p ∧
            ∀ q, AreaOutput Q e o f H' a q → SameRow Q q p) ∧
          (∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
              ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
                SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J') ∧
        (∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
          ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
          CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
          PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
          PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
          U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
          (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') ∧
          ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
            (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
              FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V')) ∧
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
        (∀ H', passes H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
          ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
          IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) ∧
        (∀ i, (∃ n, NormAt Q e o i n ∧ am_mul Q e o r n e) ↔
          ∃ H', passes H' ∧ H' e i ∧ ∀ I', passes I' → I' e i → Equivalent H' I') ∧
        (∃ H' i k, passes H' ∧ H' e i ∧ H' f k ∧ ¬ SameRow Q i k ∧ ¬ SectionMove T' H' H') ∧
        (∀ H' C', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
          CyclicAxis Q e o r t K x y z R' T' C' →
          (passes H' ↔ ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
          TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
          MotionGain Q e o U' G' b ∧ SectionMove U' H' C')) ∧
        (∀ H', passes H' →
          ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
            TableAction K (maps s H') ∧ TableAction L (maps s H') ∧
            am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s H' ∧
            ∀ I' J', PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
          SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
              ∀ u, Aligned Q e u → ¬ SameRow Q u o →
                (returns u H' I' J' ↔ SameRow Q u s) ∧
                (returns u I' J' H' ↔ SameRow Q u s) ∧
                (returns u J' H' I' ↔ SameRow Q u s)) := by
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,apart,ex,all⟩ :=
    particle_turns_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' aa bb mn mm nn prod me ne diff
  have cycle := particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz
  have mixed := particle_cyclic_mixed w two three neg mn row left right cycle.1
  have np : ¬ SameRow Q p o := fun po => ri_two_live w two ((am_zero w tp).mpr (.inr po))
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mix,allowed,law,low,high,apart,ex,?_⟩
  intro T' exchange
  have old := all T' exchange
  refine ⟨old.1.1,old.1.2.1,old.2.1,?_⟩
  have base : ∃ C', CyclicAxis Q e o r t K x y z R' T' C' := by
    obtain ⟨_,_,C',_,_,_,_,_,_,axis,_⟩ := old.2.1
    exact ⟨C',axis⟩
  have select : ∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
      SectionMove T' H' H' → (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) →
      CyclicAxis Q e o r t K x y z R' T' H' := by
    intro H' ph' mh fixed
    rintro ⟨I',pi,ih,closed⟩
    obtain ⟨B',J',_,pj,bh,jb,hj⟩ := old.1.2.1 H' ph' mh
    have ji : SectionMove R' J' I' := by
      intro u v uv k
      obtain ⟨l,vl⟩ := test.1.total v
      exact (jb uv k).trans ((bh vl k).trans (ih vl k).symm)
    exact (old.1.2.2 H' I' J' ph' mh fixed pi pj ih ji hj).1.mpr closed
  have seeds : ∀ H', CyclicAxis Q e o r t K x y z R' T' H' →
      (∀ c, H' e c → ∃ u n, am_star Q e o c u ∧ IntrinsicSum Q c u o ∧
      am_mul Q e o c u n ∧ am_mul Q e o r n e) ∧
      (∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
      ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ∧
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))  := by
    intro H' axis
    have ph' := axis.1
    have mh := axis.2.1
    have fixed : SectionMove T' H' H' := axis.2.2.1
    obtain ⟨I',J',pi,pj,ih,ji,hj⟩ := old.1.2.1 H' ph' mh
    obtain ⟨eq,complete⟩ := old.1.2.2 H' I' J' ph' mh fixed pi pj ih ji hj
    obtain ⟨raw,_,_,s,rs,ns,sz,_,_,_,_,_,_,_,_,_,_,_,act,_⟩ := complete axis
    refine ⟨?_,⟨I',pi,ih,eq.mp axis⟩,s,rs,ns,sz,act.1⟩
    intro c ec
    obtain ⟨i,ri,fit⟩ := particle_tripod_form w kc two three mixed exchange.2.2.1 ph' mh fixed
    have ic := particle_section_single w kc two three ph'.1 (particle_tripod_ends w kc ph' fit).1 ec
    obtain ⟨u,eu,_⟩ := particle_area_total w kc two three ph' e
    obtain ⟨v,uv,_⟩ := particle_area_total w kc two three ph' u
    obtain ⟨d',ii,rd⟩ := (particle_area_scale w kc two three neg ph' ri fit).1
      ⟨u,v,eu,uv,raw.1 e u v eu uv⟩
    obtain ⟨q,cq,cq',n,cn,rn⟩ := (particle_area_root w (c:=c) two neg).mp
      ⟨d',am_move w ii ic ic am_refl,rd⟩
    exact ⟨q,n,cq,cq',cn,rn⟩
  refine particle_rephase_joint w kc lp two three ph phaseGap norm td dp dl' np neg
    pair first second test.1 fr gr mixed exchange.2.2.1 exchange.2.2.2.2 base select seeds ?_
  intro H' I' J' axis pi pj ih ji hj
  obtain ⟨_,_,_,s,rs,ns,sz,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,unique⟩ :=
    (old.1.2.2 H' I' J' axis.1 axis.2.1 axis.2.2.1 pi pj ih ji hj).2 axis
  exact ⟨s,rs,ns,sz,unique⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleRephaseReturn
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

/-- At every admitted unit classify the mean-one quadratics by product
    closure and existence of an isometric scale. No exchange condition
    is placed on the candidates. -/
theorem particle_rephase_return (given : (∃ x y, Q x y) ∧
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
          let exchange := fun T' : X → X → Prop =>
            TableAction K T' ∧ TableAction L T' ∧ T' e f ∧ T' f e ∧
            ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)
          (∃ T', exchange T') ∧ ∀ T', exchange T' →
            (∀ H' a, PowerSpace Q e o K r H' → ∃ p, AreaOutput Q e o f H' a p ∧
                ∀ q, AreaOutput Q e o f H' a q → SameRow Q q p) ∧
              (∀ H', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
                  ∃ I' J', PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
                    SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J') ∧
            (∃ a b U' V', am_star Q e o a b ∧ IntrinsicSum Q a b o ∧
              ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧ ¬ SameRow Q a b ∧
              CyclicAxis Q e o r t K x y z R' T' U' ∧ CyclicAxis Q e o r t K x y z R' T' V' ∧
              PlaneFit Q e o U' (BlockTwo Q e o f) a e a o ∧
              PlaneFit Q e o V' (BlockTwo Q e o f) b e b o ∧
              U' e a ∧ U' f a ∧ V' e b ∧ V' f b ∧ ¬ Equivalent U' V' ∧
              (∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔ Equivalent U' H' ∨ Equivalent V' H') ∧
              ∃ Y', TableAction K Y' ∧ TableAction L Y' ∧ Y' e e ∧
                (∀ x z a b c, Y' x z → FramePoint Q e o f x a b → am_mul Q e o g b c →
                  FramePoint Q e o f z a c) ∧ SectionMove Y' U' (SectionScale Q e o g V')) ∧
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
            (∀ H', passes H' ↔ PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
              ∃ i k u n, H' e i ∧ H' f k ∧ am_star Q e o i u ∧
              IntrinsicSum Q u k o ∧ am_mul Q e o i u n ∧ am_mul Q e o r n e) ∧
            (∀ i, (∃ n, NormAt Q e o i n ∧ am_mul Q e o r n e) ↔
              ∃ H', passes H' ∧ H' e i ∧ ∀ I', passes I' → I' e i → Equivalent H' I') ∧
            (∃ H' i k, passes H' ∧ H' e i ∧ H' f k ∧ ¬ SameRow Q i k ∧ ¬ SectionMove T' H' H') ∧
            (∀ H' C', PowerSpace Q e o K r H' → CyclicMean Q e o t x y z H' e →
              CyclicAxis Q e o r t K x y z R' T' C' →
              (passes H' ↔ ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
              TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
              MotionGain Q e o U' G' b ∧ SectionMove U' H' C')) ∧
            (∀ H', passes H' →
              ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
                TableAction K (maps s H') ∧ TableAction L (maps s H') ∧
                am_mul Q e o s s l ∧ NormAt Q e o s d ∧ mix s H' ∧
                ∀ I' J', PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
              SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
                  ∀ u, Aligned Q e u → ¬ SameRow Q u o →
                    (returns u H' I' J' ↔ SameRow Q u s) ∧
                    (returns u I' J' H' ↔ SameRow Q u s) ∧
                    (returns u J' H' I' ↔ SameRow Q u s))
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
    particle_rephase_frame w kc lp two three four neg opp ph bz norm tp tl rl gap roots td dp dl aa bb mg mm nn mn me ne dist⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_area_return
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_closure_return
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_rephase_return
#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_turns_return
