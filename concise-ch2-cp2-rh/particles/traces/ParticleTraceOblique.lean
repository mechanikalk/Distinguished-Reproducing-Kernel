import ParticleTraceRead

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

#print axioms particle_trace_mixed
#print axioms particle_trace_oblique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
