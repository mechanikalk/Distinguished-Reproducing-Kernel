import InternalExactCycles

set_option autoImplicit false
set_option genInjectivity false

-- ParticleProbeDiagonal
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f r t k : X}
variable {F' G' : X → X → Prop}

/-- A common vanishing frame row removes the ambiguity of the
    diagonal. Its two middle coefficients are sums, so knowing
    either frame row fixes the missing terms by cancellation. -/
theorem particle_probe_diagonal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (coupled : Coupling Q e o t K Φ) (other : Coupling Q e o t K Ψ)
    (diag : ∀ x z, Φ x x z ↔ Ψ x x z) :
    ((∀ y, Φ f y o) ∧ (∀ y, Ψ f y o) ∨ (∀ y, Φ e y o) ∧ (∀ y, Ψ e y o)) →
      ∀ x, Equivalent (Φ x) (Ψ x) := by
  have eq : Equivalent (fun x z => Φ x x z) (fun x z => Ψ x x z) := diag
  have recover : Equivalent (Φ f) (Ψ f) ∨ Equivalent (Φ e) (Ψ e) →
      ∀ x, Equivalent (Φ x) (Ψ x) := by
    intro row
    obtain ⟨_,a,i,j,u,v,d,b,c,fe,ff,iu,jv,cd⟩ :=
      particle_coupling_diagonal w kc lp two three select first second coupled
    obtain ⟨pe,A,I,J,U,V,D,B,C,ge,gf,IU,JV,ce⟩ :=
      particle_coupling_diagonal w kc lp two three select first second other
    have middle : SameRow Q i I ∧ SameRow Q j J := by
      rcases row with same | same
      · obtain ⟨uu,vv,_,_⟩ := particle_chart_unique w kc two three (other.2.1 f)
          (particle_chart_equiv ff same) gf
        obtain ⟨_,bb,cc,_⟩ := particle_chart_unique w kc two three pe.1
          (particle_chart_equiv cd eq) ce
        have law := an_group w
        exact ⟨law.cancel ((ag_rows w uu am_refl am_refl).mp (an_swap w iu)) (an_swap w IU) bb,
          law.cancel ((ag_rows w vv am_refl am_refl).mp (an_swap w jv)) (an_swap w JV) cc⟩
      obtain ⟨_,ii,jj,_⟩ := particle_chart_unique w kc two three (other.2.1 e)
        (particle_chart_equiv fe same) ge
      exact ⟨ii,jj⟩
    exact particle_coupling_recover w kc lp two three four select first second coupled other eq
      (particle_chart_rows w fe ⟨am_refl,middle.1,middle.2,am_refl⟩) ge
  have blank : ∀ x, (∀ y, Φ x y o) → (∀ y, Ψ x y o) → Equivalent (Φ x) (Ψ x) := by
    intro x left right y z
    exact ⟨fun yz => particle_section_rows w kc (other.2.1 x) (right y)
        (particle_section_single w kc two three (coupled.2.1 x) (left y) yz),
      fun yz => particle_section_rows w kc (coupled.2.1 x) (left y)
        (particle_section_single w kc two three (other.2.1 x) (right y) yz)⟩
  rintro (⟨left,right⟩ | ⟨left,right⟩)
  · exact recover (.inl (blank f left right))
  exact recover (.inr (blank e left right))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbePure
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ : X → X → X → Prop}
variable {e o f r t : X}
variable {F' G' : X → X → Prop}

/-- Either frame row being blank is exactly the test for the
    outer product on the other label. The other row itself supplies
    the unique quadratic, even if both rows are blank. -/
theorem particle_probe_pure (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (wf : AxisWeight Q e o K L o F') (wg : AxisWeight Q e o K L e G')
    (coupled : Coupling Q e o t K Φ) :
    ((∀ y, Φ f y o) ↔
      ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o F' H' x)) ∧
        ∀ J', PowerSpace Q e o K r J' →
          (∀ x, Equivalent (Φ x) (OuterReading Q e o F' J' x)) → Equivalent H' J') ∧
    ((∀ y, Φ e y o) ↔
      ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o G' H' x)) ∧
        ∀ J', PowerSpace Q e o K r J' →
          (∀ x, Equivalent (Φ x) (OuterReading Q e o G' J' x)) → Equivalent H' J') := by
  have rows := ((select Φ).mp coupled).2
  have test (u v i : X) (D' : X → X → Prop) (pd : PowerSpace Q e o K e D')
      (du : D' u e) (dv : D' v o) (wd : AxisWeight Q e o K L i D')
      (recover : ∀ Ψ, Coupling Q e o t K Ψ → Equivalent (Φ u) (Ψ u) →
        Equivalent (Φ v) (Ψ v) → ∀ x, Equivalent (Φ x) (Ψ x)) :
      (∀ y, Φ v y o) ↔
        ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o D' H' x)) ∧
          ∀ J', PowerSpace Q e o K r J' →
            (∀ x, Equivalent (Φ x) (OuterReading Q e o D' J' x)) → Equivalent H' J' := by
    have blank : ∀ H', PowerSpace Q e o K r H' → ∀ y, OuterReading Q e o D' H' v y o := by
      intro H' ph y
      obtain ⟨b,hb⟩ := (particle_span w kc two three ph.1 y).1
      exact ⟨o,b,dv,hb,am_zero_left⟩
    constructor
    · intro zero
      obtain ⟨outer,_,read⟩ := particle_coupling_outer w kc lp two three select pd du wd (rows u)
      refine ⟨Φ u,rows u,recover _ outer (fun y z => (read y z).symm) ?_,?_⟩
      · intro y z
        have hit := blank (Φ u) (rows u) y
        exact ⟨fun vz => particle_section_rows w kc (outer.2.1 v) hit
            (particle_section_single w kc two three (coupled.2.1 v) (zero y) vz),
          fun vz => particle_section_rows w kc (coupled.2.1 v) (zero y)
            (particle_section_single w kc two three (outer.2.1 v) hit vz)⟩
      intro J' pj agree y z
      have readJ := (particle_coupling_outer w kc lp two three select pd du wd pj).2.2
      exact (agree u y z).trans (readJ y z)
    rintro ⟨H',ph,agree,_⟩ y
    exact (agree v y o).mpr (blank H' ph y)
  have basis := particle_primitive_basis w
  have fe := (first e e).mpr basis.2.1
  have fo := (first f o).mpr (ap_swap w basis.2.2.2 am_star_zero)
  have ge := (second f e).mpr basis.2.2.1
  have go := (second e o).mpr basis.2.2.2
  refine ⟨test e f o F' pf fe fo wf ?_,test f e e G' pg ge go wg ?_⟩
  · exact fun _ other ea fb => particle_coupling_unique w kc two three select coupled other ea fb
  exact fun _ other fb ea => particle_coupling_unique w kc two three select coupled other ea fb

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbePhase
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ : X → X → X → Prop}
variable {e o f a b r t : X}
variable {F' G' R' : X → X → Prop}

/-- A single gain on every slice is exactly the vanishing of the
    other frame row. At that axis the point and the slice would
    otherwise give two distinct gains on the same live reading. -/
theorem particle_probe_phase (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (wf : AxisWeight Q e o K L o F') (wg : AxisWeight Q e o K L e G')
    (ph : SixthPair Q e o a b) (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (coupled : Coupling Q e o t K Φ) :
    ((∀ y, Φ f y o) ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) a) ∧
    ((∀ y, Φ e y o) ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) b) := by
  have forward (i : X) (D' H' : X → X → Prop) (gain : MotionGain Q e o R' D' i)
      (power : PowerSpace Q e o K r H')
      (agree : ∀ x, Equivalent (Φ x) (OuterReading Q e o D' H' x)) :
      ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) i := by
    intro y x u c d xu xc ud
    obtain ⟨l,m,xl,hm,lm⟩ := (agree x y c).mp xc
    obtain ⟨p,q,up,hq,pq⟩ := (agree u y d).mp ud
    have qm := particle_section_single w kc two three power.1 hq hm
    exact particle_reassociate w (gain x u l p xu xl up) lm (am_move w pq am_refl qm am_refl)
  have blank (u i j : X) (D' : X → X → Prop) (pair : SixthPair Q e o i j)
      (label : ∀ x c, D' x c ↔ ap_value Q e o x u c) (gain : MotionGain Q e o R' D' i)
      (other : ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) j) : ∀ y, Φ u y o := by
    obtain ⟨v,uv⟩ := kr.total u
    obtain ⟨star,_,_,diff,_⟩ := particle_factor_six w pair
    have iv := particle_factor_eigen w kc lp label kr star pair.2.2 gain uv
    intro y
    have slice := ((select Φ).mp coupled).1 y
    obtain ⟨s,read⟩ := (particle_primitive_label w kc two three).mp slice
    obtain ⟨c,uc,_⟩ := ap_total w u s
    obtain ⟨d,ic,_⟩ := am_total w (ad_axis w iv) c
    have hit := (read u c).mpr uc
    have jc := other y u v c d uv hit ((read v d).mpr (ap_linear w uc iv ic))
    rcases ro_cases w c with zero|live
    · exact particle_section_rows (F':=fun x z => Φ x y z) w kc slice.1 hit zero
    exact False.elim (diff (particle_action_cancel w live ic jc))
  have rows := particle_probe_pure w kc lp two three select first second pf pg wf wg coupled
  refine ⟨⟨?_,blank f b a G' (sixth_reverse w ph) second gr⟩,
    ⟨?_,blank e a b F' ph first fr⟩⟩
  · intro zero
    obtain ⟨H',power,agree,_⟩ := rows.1.mp zero
    exact forward a F' H' fr power agree
  intro zero
  obtain ⟨H',power,agree,_⟩ := rows.2.mp zero
  exact forward b G' H' gr power agree

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeCollision
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K : X → X → X → Prop}
variable {e o f x r t : X}
variable {F' G' A' B' : X → X → Prop}

/-- The mixed cubic has two factorizations with the same live
    diagonal. Testing the first input at the two frame points
    distinguishes the tables in both directions. -/
theorem particle_probe_collision (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (fx : F' x e) (gx : G' x e) :
    let U := OuterReading Q e o F' B'
    let V := OuterReading Q e o G' A'
    (∀ y z, U y y z ↔ V y y z) ∧ U x x e ∧ V x x e ∧
      U e x e ∧ ¬ V e x e ∧ V f x e ∧ ¬ U f x e := by
  intro U V
  obtain ⟨a,xa⟩ := (particle_span w kc two three pa.1 x).1
  obtain ⟨b,xb⟩ := (particle_span w kc two three pb.1 x).1
  have ax := particle_section_rows w kc pa.1 xa
    (am_congr w (ff x e e a fx fx xa) am_one_left am_refl am_refl)
  have bx := particle_section_rows w kc pb.1 xb
    (am_congr w (fg x e e b fx gx xb) am_one_left am_refl am_refl)
  obtain ⟨ue,_,ve⟩ := particle_coupling_distinct w kc two three first second bx ax
  have frame := particle_primitive_basis w
  have gf := (second f e).mpr frame.2.2.1
  have fo := (first f o).mpr (ap_swap w frame.2.2.2 am_star_zero)
  refine ⟨?_,⟨e,e,fx,bx,am_one_left⟩,⟨e,e,gx,ax,am_one_left⟩,
    ue,ve,⟨e,e,gf,ax,am_one_left⟩,?_⟩
  · intro y z
    constructor
    · rintro ⟨i,j,yi,yj,ij⟩
      obtain ⟨k,yk⟩ := (particle_span w kc two three pg.1 y).1
      obtain ⟨l,yl⟩ := (particle_span w kc two three pa.1 y).1
      have lk := am_compose w (ff y i i l yi yi yl) (fg y i k j yi yk yj) ij
      exact ⟨k,l,yk,yl,aq_comm w lk (particle_section_aligned w kc pg.1 yk)⟩
    rintro ⟨k,l,yk,yl,kl⟩
    obtain ⟨i,yi⟩ := (particle_span w kc two three pf.1 y).1
    obtain ⟨j,yj⟩ := (particle_span w kc two three pb.1 y).1
    have lk := aq_comm w kl (particle_section_aligned w kc pa.1 yl)
    exact ⟨i,j,yi,yj,particle_reassociate w (ff y i i l yi yi yl) (fg y i k j yi yk yj) lk⟩
  rintro ⟨i,j,fi,_,ij⟩
  exact am_one_live w ((am_zero w ij).mpr (.inl (particle_section_single w kc two three pf.1 fi fo)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeOuter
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

/-- The second input can be any live quadratic. As in
    particle_coupling_outer, both slices have the required order.
    Here no weight on the first reading has been assumed. -/
theorem particle_probe_outer (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (pf : PowerSpace Q e o K e F') (fu : F' u e)
    (ph : PowerSpace Q e o K r H') (live : ∃ y z, H' y z ∧ ¬ SameRow Q z o) :
    Coupling Q e o t K (OuterReading Q e o F' H') ∧
      (∃ x y z, OuterReading Q e o F' H' x y z ∧ ¬ SameRow Q z o) ∧
      ∀ x, (∀ y, OuterReading Q e o F' H' x y o) ↔ F' x o := by
  have right : ∀ x, PowerSpace Q e o K r (OuterReading Q e o F' H' x) := by
    intro x
    obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
    have space := particle_power_space w kc lp r
    refine space.2.2.1 _ _ (space.2.1.1 a _ (particle_section_aligned w kc pf.1 fa) ph) ?_
    intro y z
    constructor
    · rintro ⟨b,hb,ab⟩
      exact ⟨a,b,fa,hb,ab⟩
    rintro ⟨c,b,fc,hb,cb⟩
    exact ⟨b,hb,am_move w cb (particle_section_single w kc two three pf.1 fc fa) am_refl am_refl⟩
  have ratio : ∀ y b, H' y b → SectionRatio Q e o F'
      (fun x z => OuterReading Q e o F' H' x y z) b := by
    rintro y b hb x a z fa ⟨c,d,fc,hd,cd⟩
    exact aq_comm w (am_move w cd (particle_section_single w kc two three pf.1 fc fa)
      (particle_section_single w kc two three ph.1 hd hb) am_refl) (particle_section_aligned w kc ph.1 hb)
  have left : ∀ y, PowerSpace Q e o K e (fun x z => OuterReading Q e o F' H' x y z) := by
    intro y
    obtain ⟨b,hb⟩ := (particle_span w kc two three ph.1 y).1
    have space := particle_power_space w kc lp e
    refine space.2.2.1 _ _ (space.2.1.1 b _ (particle_section_aligned w kc ph.1 hb) pf) ?_
    intro x z
    constructor
    · rintro ⟨a,fa,ba⟩
      exact ⟨a,b,fa,hb,aq_comm w ba (particle_section_aligned w kc pf.1 fa)⟩
    intro prod
    obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
    exact ⟨a,fa,ratio y b hb x a z fa prod⟩
  obtain ⟨v,c,vc,nc⟩ := live
  refine ⟨(select _).mpr ⟨left,right⟩,⟨u,v,c,⟨e,c,fu,vc,am_one_left⟩,nc⟩,?_⟩
  intro x
  constructor
  · intro all
    obtain ⟨a,b,xa,vb,ab⟩ := all v
    rcases (am_zero w ab).mp (am_refl) with ao|bo
    · exact particle_section_rows w kc pf.1 xa ao
    exact False.elim (nc (am_trans (particle_section_single w kc two three ph.1 vc vb) bo))
  intro xo y
  obtain ⟨b,yb⟩ := (particle_span w kc two three ph.1 y).1
  exact ⟨o,b,xo,yb,am_zero_left⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeRead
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

/-- The gain, the position of the blank row and a unique
    factorization characterize the same live tables. Together with
    their common ratio a diagonal now determines all inputs. -/
theorem particle_probe_read (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (wf : AxisWeight Q e o K L o F') (wg : AxisWeight Q e o K L e G')
    (fx : F' x e) (gx : G' x e)
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (ph : SixthPair Q e o a b) (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (apart : ¬ SameRow Q p l)
    (checked : ∀ Φ, Coupling Q e o t K Φ → (∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
      ∀ q, (∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q) ↔
        (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o)) :
    let probe := fun (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
    let one := fun (Φ : X → X → X → Prop) (D' : X → X → Prop) =>
      ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o D' H' x)) ∧
        ∀ J', PowerSpace Q e o K r J' →
          (∀ x, Equivalent (Φ x) (OuterReading Q e o D' J' x)) → Equivalent H' J'
    (∀ Φ, Coupling Q e o t K Φ → live Φ →
      (∀ q, probe Φ q ↔
        (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o)) ∧
      (probe Φ l ↔ one Φ F') ∧ (probe Φ p ↔ one Φ G') ∧
      (probe Φ l ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) a) ∧
      (probe Φ p ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) b) ∧
      (∀ q u, probe Φ q → probe Φ u → SameRow Q q u)) ∧
    (∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ → live Φ → live Ψ →
      (∀ x z, Φ x x z ↔ Ψ x x z) → ∀ q, probe Φ q → probe Ψ q →
        ∀ x, Equivalent (Φ x) (Ψ x)) ∧
    (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
      Coupling Q e o t K (OuterReading Q e o F' H') ∧ live (OuterReading Q e o F' H') ∧
      Coupling Q e o t K (OuterReading Q e o G' H') ∧ live (OuterReading Q e o G' H') ∧
      (∀ q, probe (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
      (∀ q, probe (OuterReading Q e o G' H') q ↔ SameRow Q q p)) ∧
    ∃ Φ Ψ, Coupling Q e o t K Φ ∧ Coupling Q e o t K Ψ ∧ live Φ ∧ live Ψ ∧
      (∀ x z, Φ x x z ↔ Ψ x x z) ∧ Φ x x e ∧ Ψ x x e ∧
      Φ e x e ∧ ¬ Ψ e x e ∧ Ψ f x e ∧ ¬ Φ f x e ∧ probe Φ l ∧ probe Ψ p := by
  intro probe live one
  have frame := particle_primitive_basis w
  have fo := (first f o).mpr (ap_swap w frame.2.2.2 am_star_zero)
  have go := (second e o).mpr frame.2.2.2
  have separate : ¬ SameRow Q l p := fun same => apart (am_rev same)
  have both : ∀ Φ, Coupling Q e o t K Φ → live Φ → (∀ y, Φ e y o) → (∀ y, Φ f y o) → False := by
    rintro Φ c ⟨x,y,z,xz,nz⟩ blankE blankF
    obtain ⟨_,_,_,_,⟨a,b,⟨d,yd,id⟩,⟨h,yh,jh⟩,ab⟩⟩ :=
      (particle_coupling_expand w kc lp two three select first second c x y z).mp xz
    have ao := (am_zero w id).mpr (.inr (particle_section_single w kc two three (c.2.1 e) yd (blankE y)))
    have bo := (am_zero w jh).mpr (.inr (particle_section_single w kc two three (c.2.1 f) yh (blankF y)))
    exact nz (am_trans (am_rev ((rc_add_zero w bo).mp ab)) ao)
  have obtainRows : ∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
      Coupling Q e o t K (OuterReading Q e o F' H') ∧ live (OuterReading Q e o F' H') ∧
      Coupling Q e o t K (OuterReading Q e o G' H') ∧ live (OuterReading Q e o G' H') ∧
      (∀ q, probe (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
      (∀ q, probe (OuterReading Q e o G' H') q ↔ SameRow Q q p) := by
    intro H' power active
    obtain ⟨cf,lf,zeroF⟩ := particle_probe_outer w kc lp two three select pf fx power active
    obtain ⟨cg,lg,zeroG⟩ := particle_probe_outer w kc lp two three select pg gx power active
    refine ⟨cf,lf,cg,lg,?_,?_⟩
    · intro q
      refine (checked _ cf lf q).trans ⟨?_,fun ql => .inl ⟨ql,(zeroF f).mpr fo⟩⟩
      rintro (⟨ql,_⟩|⟨_,blank⟩)
      · exact ql
      exact False.elim (both _ cf lf blank ((zeroF f).mpr fo))
    intro q
    refine (checked _ cg lg q).trans ⟨?_,fun qp => .inr ⟨qp,(zeroG e).mpr go⟩⟩
    rintro (⟨_,blank⟩|⟨qp,_⟩)
    · exact False.elim (both _ cg lg ((zeroG e).mpr go) blank)
    exact qp
  refine ⟨?_,?_,obtainRows,?_⟩
  · intro Φ c active
    have read := checked Φ c active
    have low : probe Φ l ↔ ∀ y, Φ f y o := by
      refine (read l).trans ⟨?_,fun zero => .inl ⟨am_refl,zero⟩⟩
      rintro (⟨_,zero⟩|⟨lp,_⟩)
      · exact zero
      exact False.elim (separate lp)
    have high : probe Φ p ↔ ∀ y, Φ e y o := by
      refine (read p).trans ⟨?_,fun zero => .inr ⟨am_refl,zero⟩⟩
      rintro (⟨pl,_⟩|⟨_,zero⟩)
      · exact False.elim (apart pl)
      exact zero
    obtain ⟨pureF,pureG⟩ := particle_probe_pure w kc lp two three select first second pf pg wf wg c
    obtain ⟨fa,gb⟩ := particle_probe_phase w kc lp two three select first second pf pg wf wg ph kr fr gr c
    refine ⟨read,low.trans pureF,high.trans pureG,low.trans fa,high.trans gb,?_⟩
    intro q u cq cu
    rcases (read q).mp cq with ⟨ql,bf⟩|⟨qp,be⟩
    · rcases (read u).mp cu with ⟨ul,_⟩|⟨_,be⟩
      · exact am_trans ql (am_rev ul)
      exact False.elim (both _ c active be bf)
    rcases (read u).mp cu with ⟨_,bf⟩|⟨up,_⟩
    · exact False.elim (both _ c active be bf)
    exact am_trans qp (am_rev up)
  · intro Φ Ψ c d lΦ lΨ diag q cq dq
    apply particle_probe_diagonal w kc lp two three four select first second c d diag
    rcases (checked Φ c lΦ q).mp cq with ⟨ql,bf⟩|⟨qp,be⟩
    · rcases (checked Ψ d lΨ q).mp dq with ⟨_,cf⟩|⟨qp,_⟩
      · exact .inl ⟨bf,cf⟩
      exact False.elim (apart (am_trans (am_rev qp) ql))
    rcases (checked Ψ d lΨ q).mp dq with ⟨ql,_⟩|⟨_,ce⟩
    · exact False.elim (apart (am_trans (am_rev qp) ql))
    exact .inr ⟨be,ce⟩
  obtain ⟨diag,xx,yy,ex,ne,fy,nf⟩ :=
    particle_probe_collision w kc two three first second pf pg pa pb ff fg fx gx
  obtain ⟨cf,lf,_,_,left,_⟩ := obtainRows B' pb
    ⟨x,e,particle_line_unit_product w kc two three pb.1 fg fx gx,am_one_live w⟩
  obtain ⟨_,_,cg,lg,_,right⟩ := obtainRows A' pa
    ⟨x,e,particle_line_unit_product w kc two three pa.1 ff fx fx,am_one_live w⟩
  exact ⟨_,_,cf,cg,lf,lg,diag,xx,yy,ex,ne,fy,nf,(left l).mpr am_refl,(right p).mpr am_refl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeParts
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

/-- Resolve both terms of the diagonal with the two complementary
    motions. A mixed or completely blank table needs no scalar gain. -/
theorem particle_probe_parts (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (ph : SixthPair Q e o a b)
    (kr : TableAction K R') (ks : TableAction K S')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (coupled : Coupling Q e o t K Φ) (other : Coupling Q e o t K Ψ)
    (dr : ∀ x y, R' x y → ∀ z, Φ y x z ↔ Ψ y x z)
    (ds : ∀ x y, S' x y → ∀ z, Φ y x z ↔ Ψ y x z) (x : X) :
    ∃ i j, OuterReading Q e o F' (Φ e) x x i ∧ OuterReading Q e o G' (Φ f) x x j ∧
      OuterReading Q e o F' (Ψ e) x x i ∧ OuterReading Q e o G' (Ψ f) x x j := by
  obtain ⟨y,xy⟩ := kr.total x
  obtain ⟨z,xz⟩ := ks.total x
  obtain ⟨u,yu⟩ := (particle_span w kc two three (coupled.2.1 y) x).1
  obtain ⟨v,zv⟩ := (particle_span w kc two three (coupled.2.1 z) x).1
  obtain ⟨n,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  have resolve {P : X → X → X → Prop} (ok : Coupling Q e o t K P)
      (left : P y x u) (right : P z x v) :
      ∃ i j A B, OuterReading Q e o F' (P e) x x i ∧ OuterReading Q e o G' (P f) x x j ∧
        IntrinsicSum Q i j n ∧ am_mul Q e o a i A ∧ am_mul Q e o b j B ∧ IntrinsicSum Q A B u := by
    obtain ⟨c,read⟩ := (particle_primitive_label w kc two three).mp (((select _).mp ok).1 x)
    have xn : P x x n := (read x n).mpr
      (ap_add w ((read y u).mp left) ((read z v).mp right) (back x y z xy xz) uv)
    have expand := particle_coupling_expand w kc lp two three select first second ok
    obtain ⟨d,h,xd,xh,i,j,⟨m,xm,dm⟩,⟨k,xk,hk⟩,ij⟩ := (expand x x n).mp xn
    obtain ⟨p,yp⟩ := (particle_span w kc two three pf.1 y).1
    obtain ⟨q,yq⟩ := (particle_span w kc two three pg.1 y).1
    obtain ⟨A,pm,_⟩ := am_total w (particle_section_aligned w kc pf.1 yp) m
    obtain ⟨B,qk,_⟩ := am_total w (particle_section_aligned w kc pg.1 yq) k
    obtain ⟨s,ab⟩ := (an_group w).reversible.toProbeSum.total A B
    have ys := (expand y x s).mpr ⟨p,q,yp,yq,A,B,⟨m,xm,pm⟩,⟨k,xk,qk⟩,ab⟩
    exact ⟨i,j,A,B,⟨d,m,xd,xm,dm⟩,⟨h,k,xh,xk,hk⟩,ij,
      particle_reassociate w (fr x y d p xy xd yp) dm pm,
      particle_reassociate w (gr x y h q xy xh yq) hk qk,
      (ag_rows w am_refl am_refl (particle_section_single w kc two three (ok.2.1 y) ys left)).mp ab⟩
  obtain ⟨i,j,_,_,ff,gg,ij,ai,bj,ab⟩ := resolve coupled yu zv
  obtain ⟨l,m,_,_,ff',gg',lm,al,bm,cd⟩ := resolve other ((dr x y xy u).mp yu) ((ds x z xz v).mp zv)
  obtain ⟨il,jm⟩ := particle_trace_cancel w (particle_factor_six w ph).2.2.2.1 ai bj al bm ij lm ab cd
  have transfer {D' H' : X → X → Prop} {l i : X}
      (pd : PowerSpace Q e o K e D') (hp : PowerSpace Q e o K r H')
      (dl : OuterReading Q e o D' H' x x l) (li : SameRow Q l i) :
      OuterReading Q e o D' H' x x i := by
    obtain ⟨d,h,xd,xh,dh⟩ := dl
    have sm := ((particle_power_space w kc lp r).2.1.1 d H'
      (particle_section_aligned w kc pd.1 xd) hp).1
    obtain ⟨h',xh',dh'⟩ := particle_section_rows w kc sm (x:=x) (y:=l) ⟨h,xh,dh⟩ li
    exact ⟨d,h',xd,xh',dh'⟩
  have pq := ((select _).mp other).2
  exact ⟨i,j,ff,gg,transfer pf (pq e) ff' (am_rev il),transfer pg (pq f) gg' (am_rev jm)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeShift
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

/-- The two complementary diagonals determine every coupling. The
    comparison keeps their order but uses no orientation preference. -/
theorem particle_probe_shift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (wf : AxisWeight Q e o K L o F') (wg : AxisWeight Q e o K L e G')
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (ph : SixthPair Q e o a b)
    (kr : TableAction K R') (ks : TableAction K S')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (coupled : Coupling Q e o t K Φ) (other : Coupling Q e o t K Ψ)
    (dr : ∀ x y, R' x y → ∀ z, Φ y x z ↔ Ψ y x z)
    (ds : ∀ x y, S' x y → ∀ z, Φ y x z ↔ Ψ y x z) :
    ∀ x, Equivalent (Φ x) (Ψ x) := by
  have parts := particle_probe_parts w kc lp two three select first second pf pg ph kr ks fr gr
    back coupled other dr ds
  have recover (u v i : X) (D' : X → X → Prop) (pd : PowerSpace Q e o K e D')
      (du : D' u e) (dv : D' v o) (wd : AxisWeight Q e o K L i D')
      (axis : ∀ P Q' : X → X → X → Prop, (∀ y, P v y o) → (∀ y, Q' v y o) →
        ((∀ y, P f y o) ∧ (∀ y, Q' f y o)) ∨ ((∀ y, P e y o) ∧ (∀ y, Q' e y o)))
      (agree : ∀ x, ∃ j, OuterReading Q e o D' (Φ u) x x j ∧ OuterReading Q e o D' (Ψ u) x x j) :
      Equivalent (Φ u) (Ψ u) := by
    have pu := ((select Φ).mp coupled).2 u
    have qu := ((select Ψ).mp other).2 u
    obtain ⟨left,_,l⟩ := particle_coupling_outer w kc lp two three select pd du wd pu
    obtain ⟨right,_,readRight⟩ := particle_coupling_outer w kc lp two three select pd du wd qu
    have blank {H' : X → X → Prop} (power : PowerSpace Q e o K r H') :
        ∀ y, OuterReading Q e o D' H' v y o := by
      intro y
      obtain ⟨n,hn⟩ := (particle_span w kc two three power.1 y).1
      exact ⟨o,n,dv,hn,am_zero_left⟩
    have diag : ∀ x z, OuterReading Q e o D' (Φ u) x x z ↔ OuterReading Q e o D' (Ψ u) x x z := by
      intro x z
      obtain ⟨j,lj,rj⟩ := agree x
      exact ⟨fun lz => particle_section_rows w kc (right.2.1 x) rj
          (particle_section_single w kc two three (left.2.1 x) lj lz),
        fun rz => particle_section_rows w kc (left.2.1 x) lj
          (particle_section_single w kc two three (right.2.1 x) rj rz)⟩
    have restore := particle_probe_diagonal w kc lp two three four select first second left right diag
    intro y z
    exact (l y z).symm.trans ((restore (axis _ _ (blank pu) (blank qu)) u y z).trans (readRight y z))
  have basis := particle_primitive_basis w
  refine particle_coupling_unique w kc two three select coupled other ?_ ?_
  · refine recover e f o F' pf ((first e e).mpr basis.2.1)
      ((first f o).mpr (ap_swap w basis.2.2.2 am_star_zero)) wf (fun _ _ l r => .inl ⟨l,r⟩) ?_
    intro x
    obtain ⟨i,_,fi,_,gi,_⟩ := parts x
    exact ⟨i,fi,gi⟩
  refine recover f e e G' pg ((second f e).mpr basis.2.2.1) ((second e o).mpr basis.2.2.2)
    wg (fun _ _ l r => .inr ⟨l,r⟩) ?_
  intro x
  obtain ⟨_,j,_,fj,_,gj⟩ := parts x
  exact ⟨j,fj,gj⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeAxis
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

/-- A proportional reading has the same gain. -/
theorem particle_probe_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K e F') (gain : MotionGain Q e o R' F' a)
    (ratio : SectionRatio Q e o F' W' s) :
    MotionGain Q e o R' W' a := by
  intro x y i j xy xi yj
  obtain ⟨b,xb⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨c,yc⟩ := (particle_span w kc two three pf.1 y).1
  exact particle_trace_commute w (gain x y b c xy xb yc) (ratio _ _ _ xb xi) (ratio _ _ _ yc yj)


/-- A single zero on the other axis determines both gains in the
    moving frame. The converse uses the distinct critical phases. -/
theorem particle_probe_axis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : SixthPair Q e o a b) (base : PlaneFrame Q e o e u v)
    (first : ∀ x z, F' x z ↔ ap_value Q e o x u z)
    (second : ∀ x z, G' x z ↔ ap_value Q e o x v z)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pair : PairResolution Q e o W' Z') (kr : TableAction K R') (ku : TableAction K U')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (wu : MotionGain Q e o U' W' a) (zu : MotionGain Q e o U' Z' b) :
    W' v o ↔ Equivalent U' R' := by
  obtain ⟨p,q,frame,wp,zq⟩ := (particle_resolution_labels w kc lp).mp pair
  constructor
  · intro zero
    have pv := ap_swap w ((wp v o).mp zero) am_star_zero
    have np : ¬ SameRow Q p o := fun h => frame.1 ((ah_anisotropic w frame.2.1).mpr h)
    have nv : ¬ SameRow Q v o := fun h => base.1 ((ah_anisotropic w base.2.2.1).mpr h)
    obtain ⟨_,vq⟩ := (particle_primitive_perp w np nv pv q).mp frame.2.2.2
    have vu := ap_swap w base.2.2.2 am_star_zero
    have uq := ap_swap w (ap_linear w vu vq (am_zero_right w (ad_axis w vq))) am_star_zero
    have swap : PlaneFrame Q e o e v u := ⟨base.1,base.2.2.1,base.2.1,vu⟩
    obtain ⟨_,_,fw⟩ := particle_factor_axis w base first wp frame.2.1 zero
    obtain ⟨_,_,gz⟩ := particle_factor_axis w swap second zq frame.2.2.1 ((zq u o).mpr uq)
    exact particle_factor_unique w kc lp pair ku kr wu zu
      (particle_probe_gain w kc two three pf fr fw) (particle_probe_gain w kc two three pg gr gz)
      am_refl am_refl
  intro same
  have rev := sixth_reverse w ph
  obtain ⟨y,vy⟩ := kr.total v
  obtain ⟨s,vs,_⟩ := ap_total w v p
  have by' := particle_factor_eigen w kc lp second kr (particle_factor_six w rev).1 rev.2.2 gr vy
  obtain ⟨d,bs,_⟩ := am_total w ph.1 s
  have as' := wu v y s d ((same _ _).mpr vy) ((wp v s).mpr vs)
    ((wp y d).mpr (ap_linear w vs by' bs))
  rcases ro_cases w s with so|nz
  · exact (wp v o).mpr (ap_compat w vs am_refl am_refl so)
  exact False.elim ((particle_factor_six w ph).2.2.2.1 (particle_action_cancel w nz as' bs))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeMotion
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

/-- A single zero determines the entire complementary motion. -/
theorem particle_probe_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (ph : SixthPair Q e o a b) (kr : TableAction K R') (ks : TableAction K S')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (checked : ∀ Φ, Coupling Q e o t K Φ → (∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
      ∀ q, (∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q) ↔
        (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o))
    (pair : PairResolution Q e o W' Z')
    (pw : PowerSpace Q e o K e W') (pz : PowerSpace Q e o K e Z')
    (ku : TableAction K U') (wu : MotionGain Q e o U' W' a) (zu : MotionGain Q e o U' Z' b) :
    let probe := fun (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
    (W' f o ↔ Equivalent U' R') ∧ (W' e o ↔ Equivalent U' S') ∧
    (Z' f o ↔ Equivalent U' S') ∧ (Z' e o ↔ Equivalent U' R') ∧
    ∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
      Coupling Q e o t K (OuterReading Q e o W' H') ∧ live (OuterReading Q e o W' H') ∧
      Coupling Q e o t K (OuterReading Q e o Z' H') ∧ live (OuterReading Q e o Z' H') ∧
      (∀ q, probe (OuterReading Q e o W' H') q ↔
        (SameRow Q q l ∧ Equivalent U' R') ∨ (SameRow Q q p ∧ Equivalent U' S')) ∧
      (∀ q, probe (OuterReading Q e o Z' H') q ↔
        (SameRow Q q l ∧ Equivalent U' S') ∨ (SameRow Q q p ∧ Equivalent U' R')) := by
  intro probe live
  have base := particle_primitive_basis w
  have swap : PlaneFrame Q e o e f e :=
    ⟨base.1,base.2.2.1,base.2.1,ap_swap w base.2.2.2 am_star_zero⟩
  have rev := sixth_reverse w ph
  have other := particle_factor_flip w kc lp pair
  have wf := particle_probe_axis w kc lp two three ph base first second pf pg pair kr ku fr gr wu zu
  have we := particle_probe_axis w kc lp two three ph swap second first pg pf pair ks ku gs fs wu zu
  have zf := particle_probe_axis w kc lp two three rev base first second pf pg other ks ku fs gs zu wu
  have ze := particle_probe_axis w kc lp two three rev swap second first pg pf other kr ku gr fr zu wu
  refine ⟨wf,we,zf,ze,?_⟩
  intro H' power active
  obtain ⟨u,v,frame,label,partner⟩ := (particle_resolution_labels w kc lp).mp pair
  obtain ⟨cw,lw,zeroW⟩ := particle_probe_outer w kc lp two three select pw
    ((label u e).mpr frame.2.1) power active
  obtain ⟨cz,lz,zeroZ⟩ := particle_probe_outer w kc lp two three select pz
    ((partner v e).mpr frame.2.2.1) power active
  refine ⟨cw,lw,cz,lz,?_,?_⟩
  · intro q
    refine (checked _ cw lw q).trans ?_
    exact or_congr (and_congr Iff.rfl ((zeroW f).trans wf))
      (and_congr Iff.rfl ((zeroW e).trans we))
  intro q
  refine (checked _ cz lz q).trans ?_
  exact or_congr (and_congr Iff.rfl ((zeroZ f).trans zf))
    (and_congr Iff.rfl ((zeroZ e).trans ze))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeTransport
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

/-- A common response can be transported without demanding any
    weights or a prescribed degree of the product. -/
theorem particle_probe_pull (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (back : ∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v))
    (wf : SectionMove T' W' F')
    (both : ∀ x y u v, T' x u → T' y v → ∀ z, Ψ x y z ↔ Φ u v z) (q : X) :
    let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    measure F' R' S' Φ q → measure W' U' V' Ψ q := by
  intro measure known y
  obtain ⟨v,yv⟩ := kt.total y
  obtain ⟨C',prod,gain⟩ := known v
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have pull : ∃ D', SectionMove T' D' C' := by
    obtain ⟨j,_,_,_,mode,_⟩ := gain
    obtain ⟨D',_,move⟩ := particle_space_pull (particle_power_space w kc lp j)
      kt ((hs_same_group sol _).2.mp kt) mode.1
    exact ⟨D',fun {x u} xu z => move x u z xu⟩
  obtain ⟨D',dc⟩ := pull
  refine ⟨D',?_,(particle_covariance_census w kc lp kt pass back dc q).mpr gain⟩
  intro x a b c xa xb xc
  obtain ⟨u,xu⟩ := kt.total x
  exact prod _ a b c ((wf xu a).mp xa) ((both _ _ _ _ xu yv b).mp xb) ((dc xu c).mp xc)


/-- Move the two inputs, reference and motions together. Every
    candidate value survives in both directions. -/
theorem particle_probe_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (back : ∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v))
    (wf : SectionMove T' W' F')
    (both : ∀ x y u v, T' x u → T' y v → ∀ z, Ψ x y z ↔ Φ u v z) (q : X) :
    let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    measure W' U' V' Ψ q ↔ measure F' R' S' Φ q := by
  intro measure
  refine ⟨?_,particle_probe_pull w kc lp kt pass back wf both q⟩
  exact particle_probe_pull w kc lp (hs_action_reverse kt)
    (fun u v x y xu yv => (pass x y u v xu yv).symm)
    (fun u v x y xu yv => (back x y u v xu yv).symm)
    (fun {_ _} xu z => (wf xu z).symm)
    (fun u v x y xu yv z => (both x y u v xu yv z).symm) q


/-- Independent pullbacks of the two factors reproduce the entire table. -/
theorem particle_probe_table (wf : SectionMove T' W' F') (dh : SectionMove T' D' H') :
    ∀ x y u v, T' x u → T' y v → ∀ z,
      OuterReading Q e o W' D' x y z ↔ OuterReading Q e o F' H' u v z := by
  intro x y u v xu yv z
  constructor
  · rintro ⟨a,b,xa,yb,ab⟩
    exact ⟨a,b,(wf xu a).mp xa,(dh yv b).mp yb,ab⟩
  rintro ⟨a,b,ua,vb,ab⟩
  exact ⟨a,b,(wf xu a).mpr ua,(dh yv b).mpr vb,ab⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeRestore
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

/-- Every live second reading can be seen from the old frame.
    Reindexing the full observation restores both original ratios. -/
theorem particle_probe_restore (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (back : ∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v))
    (wf : SectionMove T' W' F') (zg : SectionMove T' Z' G') :
    let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
      (∀ q, measure F' R' S' (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
      (∀ q, measure F' R' S' (OuterReading Q e o G' H') q ↔ SameRow Q q p)) →
    ∀ D', PowerSpace Q e o K r D' → (∃ x z, D' x z ∧ ¬ SameRow Q z o) →
      ∃ H', PowerSpace Q e o K r H' ∧ SectionMove T' D' H' ∧
        (∀ x y u v, T' x u → T' y v → ∀ z,
          (OuterReading Q e o W' D' x y z ↔ OuterReading Q e o F' H' u v z) ∧
          (OuterReading Q e o Z' D' x y z ↔ OuterReading Q e o G' H' u v z)) ∧
        (∀ q, measure W' U' V' (OuterReading Q e o W' D') q ↔ SameRow Q q l) ∧
        (∀ q, measure W' U' V' (OuterReading Q e o Z' D') q ↔ SameRow Q q p) := by
  intro measure original D' pd
  rintro ⟨x,a,xa,na⟩
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have lt := (hs_same_group sol _).2.mp kt
  obtain ⟨H',ph,move⟩ := particle_space_pull (particle_power_space w kc lp r)
    (hs_action_reverse kt) (hs_action_reverse lt) pd
  have dh : SectionMove T' D' H' := fun {x u} xu z => (move u x z xu).symm
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨lo,hi⟩ := original _ ph ⟨u,a,(dh xu a).mp xa,na⟩
  have left := particle_probe_table (Q:=Q) (e:=e) (o:=o)
    (T':=T') (W':=W') (F':=F') (D':=D') (H':=H') wf dh
  have right := particle_probe_table (Q:=Q) (e:=e) (o:=o)
    (T':=T') (W':=Z') (F':=G') (D':=D') (H':=H') zg dh
  refine ⟨H',ph,dh,fun x y u v xu yv z => ⟨left x y u v xu yv z,right x y u v xu yv z⟩,?_,?_⟩
  · exact fun q => (particle_probe_transport w kc lp kt pass back wf left q).trans (lo q)
  exact fun q => (particle_probe_transport w kc lp kt pass back wf right q).trans (hi q)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeMix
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

/-- At an exact cycle the two diagonal area evaluations and the
    mixed evaluation determine all four entries of the moved pair. -/
theorem particle_probe_mix (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (ph : PowerSpace Q e o K r H')
    (ei : H' e i) (fk : H' f k)
    (mean : CyclicMean Q e o t x y z H' j) (jz : am_mul Q e o j Z e)
    (length : ∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (wf : SectionMove (AreaOutput Q e o f H') W' F')
    (zg : SectionMove (AreaOutput Q e o f H') Z' G') :
    ∃ i j k b c s, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e ∧
      W' e j ∧ Z' e b ∧ W' f c ∧ Z' f s ∧ IntrinsicSum Q j s o ∧
      (∃ u, am_mul Q e o r i u ∧ IntrinsicSum Q u b o) ∧ am_mul Q e o r k c ∧
      ¬ W' e o ∧ ¬ Z' e o := by
  obtain ⟨n,h,ni,tn,rh⟩ := length
  have live : ¬ SameRow Q i o := by
    intro io
    have ho := (am_zero w tn).mpr (.inr ((norm_zero w ni).mpr io))
    exact am_one_live w ((am_zero w rh).mpr (.inr ho))
  obtain ⟨u,eu,_⟩ := particle_area_total w kc two three ph e
  obtain ⟨v,fv,_⟩ := particle_area_total w kc two three ph f
  have uf := particle_mean_entry w kc two three ph (particle_section_aligned w kc ph.1 ei)
    (ad_axis w jz) (particle_section_aligned w kc ph.1 fk) fit eu
  have ve := particle_closure_polar w kc two three ph eu fv uf
  obtain ⟨a,ri,ue⟩ := particle_closure_diagonal w kc two three ph eu ei
  obtain ⟨c,rk,vf⟩ := particle_closure_diagonal w kc two three ph fv fk
  obtain ⟨b,ab,_⟩ := (an_group w).inverse a
  obtain ⟨s,js,_⟩ := (an_group w).inverse j
  refine ⟨i,j,k,b,c,s,ei,fk,mean,jz,
    (wf eu j).mpr ((first u j).mpr (wa_read w uf)),
    (zg eu b).mpr ((second u b).mpr (wa_other w (wa_flip w ue ab))),
    (wf fv c).mpr ((first v c).mpr (wa_read w vf)),
    (zg fv s).mpr ((second v s).mpr (wa_other w (wa_flip w ve js))),
    js,⟨a,ri,ab⟩,rk,?_,?_⟩
  · intro wo
    have jo := wa_unique w uf (wa_first w ((first u o).mp ((wf eu o).mp wo)))
    exact am_one_live w ((am_zero w jz).mpr (.inl jo))
  intro zo
  have ao := wa_unique w ue (wa_flip w (wa_second w ((second u o).mp ((zg eu o).mp zo)))
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1)
  rcases (am_zero w ri).mp ao with ro|io
  · exact ri_two_live w two ro
  exact live io

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeSlice
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ : X → X → X → Prop}
variable {e o f r t : X}
variable {F' G' A' B' : X → X → Prop}

/-- Multiplying a slice by the first label gives a quadratic.
    Its coefficients on the square and the mixed product are the
    two frame readings of that same slice, including blank readings. -/
theorem particle_probe_slice (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pa : PowerSpace Q e o K r A')
    (pb : PowerSpace Q e o K r B')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (coupled : Coupling Q e o t K Φ) (y d h : X) (yd : Φ e y d) (yh : Φ f y h) :
    ∃ C', PowerSpace Q e o K r C' ∧ SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
      ∀ D', PowerSpace Q e o K r D' → SectionProduct Q e o F' (fun x z => Φ x y z) D' →
        Equivalent D' (SectionAdd Q (SectionScale Q e o d A') (SectionScale Q e o h B')) := by
  have slice := ((select Φ).mp coupled).1 y
  obtain ⟨C',pc,fc⟩ := particle_product_make w kc two three pf slice
  refine ⟨C',pc,fc,?_⟩
  intro D' pd prod x z
  have rd := particle_section_aligned w kc (coupled.2.1 e) yd
  have rh := particle_section_aligned w kc (coupled.2.1 f) yh
  have linear := (particle_power_space w kc lp r).2.1
  have mix := linear.2 _ _ (linear.1 d A' rd pa) (linear.1 h B' rh pb)
  have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
  obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three pg.1 x).1
  obtain ⟨i,ai⟩ := (particle_span w kc two three pa.1 x).1
  obtain ⟨j,bj⟩ := (particle_span w kc two three pb.1 x).1
  obtain ⟨u,da,_⟩ := am_total w rd a
  obtain ⟨v,hb,_⟩ := am_total w rh b
  obtain ⟨s,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  have xy := (particle_coupling_expand w kc lp two three select first second coupled x y s).mpr
    ⟨a,b,fa,gb,u,v,⟨d,yd,aq_comm w da (particle_section_aligned w kc pf.1 fa)⟩,
      ⟨h,yh,aq_comm w hb (particle_section_aligned w kc pg.1 gb)⟩,uv⟩
  obtain ⟨p,di,_⟩ := am_total w rd i
  obtain ⟨q,hj,_⟩ := am_total w rh j
  have au := raq_cross w da (ff x a a i fa fa ai) di
  have av := raq_cross w hb (fg x a b j fa gb bj) hj
  have forward : ∀ l, D' x l →
      SectionAdd Q (SectionScale Q e o d A') (SectionScale Q e o h B') x l :=
    fun l dl => ⟨p,q,⟨i,ai,di⟩,⟨j,bj,hj⟩,ag_distrib w uv au av (prod x a s l fa xy dl)⟩
  refine ⟨forward z,?_⟩
  intro mz
  obtain ⟨l,dl⟩ := (particle_span w kc two three pd.1 x).1
  exact particle_section_rows w kc pd.1 dl
    (particle_section_single w kc two three mix.1 (forward l dl) mz)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeScale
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

/-- Rescaling commutes with the two-image sum, even for zero scale. -/
theorem particle_probe_scale (w : rw_marked Q e o f M D₀ P)
    (tr : TraceGain Q e o R' S' A' g) :
    TraceGain Q e o R' S' (SectionScale Q e o d A') g := by
  rintro x y z u v h p xy xz ⟨a,xa,da⟩ ⟨b,yb,db⟩ ⟨c,zc,dc⟩ vh
  obtain ⟨s,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  have gp := tr x y z a b c s xy xz xa yb zc bc
  exact particle_trace_commute w gp da (particle_merge w bc db dc vh)


/-- The common unit reading detects the zero multiplier. -/
theorem particle_probe_zero (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pa : PowerSpace Q e o K r A') (ax : A' x e) (rd : Aligned Q e d) :
    (∀ x, SectionScale Q e o d A' x o) ↔ SameRow Q d o := by
  constructor
  · intro zero
    obtain ⟨a,xa,da⟩ := zero x
    exact am_congr w (am_one_right w rd) da am_refl
      (particle_section_single w kc two three pa.1 ax xa)
  intro blank y
  obtain ⟨a,ya⟩ := (particle_span w kc two three pa.1 y).1
  exact ⟨a,ya,am_move w am_zero_left (am_rev blank) am_refl am_refl⟩


/-- A trace gain gives a census witness at the intrinsic count,
    including for blank slices. -/
theorem particle_probe_count (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (tq : am_mul Q e o t q u)
    (tr : TraceGain Q e o R' S' H' u) :
    CensusGain Q e o K R' S' H' q := by
  have cr := rc_succ (count_one w) two
  obtain ⟨v,tt,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ cr three))) t
  exact ⟨r,t,v,u,⟨ph,tr⟩,(thermal_census_shape w cr (an_swap w three) tt).mpr
    ⟨am_refl,am_refl⟩,tq⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeSplit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K : X → X → X → Prop}
variable {e o f g r t : X}
variable {R' S' H' A' B' : X → X → Prop}

/-- For a sum of two readings with distinct trace gains, the whole
    has either gain exactly when the other component vanishes. The
    zero reading is included in both equivalences. -/
theorem particle_probe_split (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kr : TableAction K R') (ks : TableAction K S') (diff : ¬ SameRow Q g r)
    (ph : PowerSpace Q e o K r H') (pa : PowerSpace Q e o K r A')
    (pb : PowerSpace Q e o K r B') (eq : Equivalent H' (SectionAdd Q A' B'))
    (left : TraceGain Q e o R' S' A' g) (right : TraceGain Q e o R' S' B' r) :
    (TraceGain Q e o R' S' H' g ↔ ∀ x, B' x o) ∧
    (TraceGain Q e o R' S' H' r ↔ ∀ x, A' x o) := by
  have add := (an_group w).reversible.toProbeSum.total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have atPoint : ∀ x, (TraceGain Q e o R' S' H' g → B' x o) ∧
      (TraceGain Q e o R' S' H' r → A' x o) := by
    intro x
    obtain ⟨y,xy⟩ := kr.total x
    obtain ⟨z,xz⟩ := ks.total x
    obtain ⟨u,xu⟩ := (particle_span w kc two three ph.1 x).1
    obtain ⟨m,ym⟩ := (particle_span w kc two three ph.1 y).1
    obtain ⟨n,zn⟩ := (particle_span w kc two three ph.1 z).1
    obtain ⟨a,b,xa,xb,ab⟩ := (eq x u).mp xu
    obtain ⟨i,j,yi,yj,ij⟩ := (eq y m).mp ym
    obtain ⟨p,q,zp,zq,pq⟩ := (eq z n).mp zn
    obtain ⟨A,ip⟩ := add i p
    obtain ⟨B,jq⟩ := add j q
    obtain ⟨s,mn⟩ := add m n
    have ga := left x y z a i p A xy xz xa yi zp ip
    have rb := right x y z b j q B xy xz xb yj zq jq
    have AB := raq_medial w ij pq ip jq mn
    constructor
    · intro gain
      have gu := gain x y z u m n s xy xz xu ym zn mn
      have bo := (particle_trace_cancel w diff ga rb gu (am_zero_right w (ad_axis w rb))
        ab (zero u).2 AB (zero s).2).2
      exact particle_section_rows w kc pb.1 xb bo
    intro gain
    have ru := gain x y z u m n s xy xz xu ym zn mn
    have ao := (particle_trace_cancel w diff ga rb (am_zero_right w (ad_axis w ga)) ru
      ab (zero u).1 AB (zero s).1).1
    exact particle_section_rows w kc pa.1 xa ao
  refine ⟨⟨fun gain x => (atPoint x).1 gain,?_⟩,⟨fun gain x => (atPoint x).2 gain,?_⟩⟩
  · intro vanish
    have read : ∀ x u, H' x u → A' x u := by
      intro x u xu
      obtain ⟨a,b,xa,xb,ab⟩ := (eq x u).mp xu
      have bo := particle_section_single w kc two three pb.1 xb (vanish x)
      exact particle_section_rows w kc pa.1 xa ((rc_add_zero w bo).mp ab)
    intro x y z a b c d xy xz xa yb zc bc
    exact left x y z a b c d xy xz (read x a xa) (read y b yb) (read z c zc) bc
  intro vanish
  have read : ∀ x u, H' x u → B' x u := by
    intro x u xu
    obtain ⟨a,b,xa,xb,ab⟩ := (eq x u).mp xu
    have ao := particle_section_single w kc two three pa.1 xa (vanish x)
    exact particle_section_rows w kc pb.1 xb ((rc_add_zero w ao).mp (an_swap w ab))
  intro x y z a b c d xy xz xa yb zc bc
  exact right x y z a b c d xy xz (read x a xa) (read y b yb) (read z c zc) bc

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeDecide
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

/-- Before the common scalar has been specified, determine what
    each coefficient can contribute to its census. -/
theorem particle_probe_decide (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (tl : am_mul Q e o t l g) (tp : am_mul Q e o t p r)
    (kr : TableAction K R') (ks : TableAction K S')
    (diff : ¬ SameRow Q g r)
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ax : A' x e) (bx : B' x e)
    (ar : TraceGain Q e o R' S' A' g) (br : TraceGain Q e o R' S' B' r)
    (rd : Aligned Q e d) (rh : Aligned Q e h) (pc : PowerSpace Q e o K r C')
    (eq : Equivalent C' (SectionAdd Q (SectionScale Q e o d A') (SectionScale Q e o h B'))) :
    (∀ q, CensusGain Q e o K R' S' C' q →
      (SameRow Q q l ∨ SameRow Q d o) ∧ (SameRow Q q p ∨ SameRow Q h o)) ∧
    (∀ q, SameRow Q q l → SameRow Q h o → CensusGain Q e o K R' S' C' q) ∧
    (∀ q, SameRow Q q p → SameRow Q d o → CensusGain Q e o K R' S' C' q) := by
  have space := particle_power_space w kc lp r
  have pd := space.2.1.1 d _ rd pa
  have ph := space.2.1.1 h _ rh pb
  have left := particle_probe_scale (d:=d) w ar
  have right := particle_probe_scale (d:=h) w br
  obtain ⟨lo,hi⟩ := particle_probe_split w kc two three kr ks diff pc pd ph eq left right
  have low := lo.trans (particle_probe_zero w kc two three pb bx rh)
  have high := hi.trans (particle_probe_zero w kc two three pa ax rd)
  refine ⟨?_,fun q ql ho => particle_probe_count w two three pc
    (am_move w tl am_refl (am_rev ql) am_refl) (low.mpr ho),
    fun q qp blank => particle_probe_count w two three pc
    (am_move w tp am_refl (am_rev qp) am_refl) (high.mpr blank)⟩
  intro q read
  have cr := rc_succ (count_one w) two
  have order : SectionOrder Q e o K r := ⟨A',pa.1,⟨x,e,ax,am_one_live w⟩,pa.2⟩
  obtain ⟨Z',_,pz,zero⟩ := particle_space_blank w kc two three space pc cr
  rcases particle_space_test w kc two three four order pc pz zero with live|blank
  · obtain ⟨u,tq,resp⟩ := (particle_third_census w kc two three pc live).mp read
    obtain ⟨y,v,yv,nv⟩ := live
    have nt := roc_live w cr three
    rcases particle_trace_choice w kc two three kr ks diff pc.1 pd.1 ph.1 eq left right resp yv nv with ug|ur
    · exact ⟨.inl ((am_cancel w nt tq tl).mpr ug),.inr (low.mp (particle_trace_row w resp (am_rev ug)))⟩
    exact ⟨.inr (high.mp (particle_trace_row w resp (am_rev ur))),.inl ((am_cancel w nt tq tp).mpr ur)⟩
  have empty : ∀ x z, C' x z → SameRow Q z o :=
    fun x z xz => particle_section_single w kc two three pz.1 ((blank x z).mp xz) (zero x)
  have any : ∀ u, Aligned Q e u → TraceGain Q e o R' S' C' u := by
    intro u ru x y z a b c s _ _ xa yb zc bc
    have so := am_trans (am_rev ((rc_add_zero w (empty z c zc)).mp bc)) (empty y b yb)
    exact am_move w (am_zero_right w ru) am_refl (am_rev (empty x a xa)) (am_rev so)
  exact ⟨.inr (high.mp (any r (an_sum_axis w am_unit am_unit two))),
    .inr (low.mp (any g (an_axis w neg).1))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeClassify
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

/-- On the entire two-input table ask for a common census value of
    the products with the first reading. No order, scalar or splitting
    of the table is part of that question. -/
theorem particle_probe_classify (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (tl : am_mul Q e o t l g) (tp : am_mul Q e o t p r)
    (kr : TableAction K R') (ks : TableAction K S')
    (diff : ¬ SameRow Q g r)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ax : A' x e) (bx : B' x e)
    (ar : TraceGain Q e o R' S' A' g) (br : TraceGain Q e o R' S' B' r)
    (apart : ¬ SameRow Q p l)
    (coupled : Coupling Q e o t K Φ)
    (active : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) :
    let probe := fun (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    ∀ q, probe Φ q ↔
      (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o) := by
  intro probe q
  have slice := ((select Φ).mp coupled).1
  have prepare := particle_probe_slice w kc lp two three select first second pf pa pb ff fg coupled
  have read {d h : X} {C' : X → X → Prop} := particle_probe_decide (d:=d) (h:=h) (C':=C') w kc lp two three four neg tl tp kr ks diff pa pb ax bx ar br
  have row := coupled.2.1
  constructor
  · intro answer
    have forced : ∀ y, (SameRow Q q l ∨ Φ e y o) ∧ (SameRow Q q p ∨ Φ f y o) := by
      intro y
      obtain ⟨d,yd⟩ := (particle_span w kc two three (row e) y).1
      obtain ⟨h,yh⟩ := (particle_span w kc two three (row f) y).1
      obtain ⟨_,_,_,all⟩ := prepare y d h yd yh
      obtain ⟨C',prod,gain⟩ := answer y
      have sc : SectionSpan Q e o (fun _ => True) K C' := by
        obtain ⟨_,_,_,_,jm,_⟩ := gain
        exact jm.1.1
      have pc : PowerSpace Q e o K r C' :=
        ⟨sc,particle_product_power w kc two three pf (slice y) sc prod two⟩
      obtain ⟨left,right⟩ := (read (particle_section_aligned w kc (row e) yd)
        (particle_section_aligned w kc (row f) yh) pc (all C' pc prod)).1 q gain
      constructor
      · rcases left with ql|zero
        · exact .inl ql
        exact .inr (particle_section_rows w kc (row e) yd zero)
      rcases right with qp|zero
      · exact .inl qp
      exact .inr (particle_section_rows w kc (row f) yh zero)
    have which : SameRow Q q l ∨ SameRow Q q p := by
      obtain ⟨u,y,z,uy,nz⟩ := active
      obtain ⟨i,j,fi,gj,⟨a,b,⟨d,yd,id⟩,⟨h,yh,jh⟩,ab⟩⟩ :=
        (particle_coupling_expand w kc lp two three select first second coupled u y z).mp uy
      obtain ⟨left,right⟩ := forced y
      rcases left with ql|yo
      · exact .inl ql
      rcases right with qp|yz
      · exact .inr qp
      have ao := (am_zero w id).mpr (.inr (particle_section_single w kc two three (row e) yd yo))
      have bo := (am_zero w jh).mpr (.inr (particle_section_single w kc two three (row f) yh yz))
      exact False.elim (nz (am_trans (am_rev ((rc_add_zero w bo).mp ab)) ao))
    rcases which with ql|qp
    · refine .inl ⟨ql,?_⟩
      intro y
      rcases (forced y).2 with qp|zero
      · exact False.elim (apart (am_trans (am_rev qp) ql))
      exact zero
    refine .inr ⟨qp,?_⟩
    intro y
    rcases (forced y).1 with ql|zero
    · exact False.elim (apart (am_trans (am_rev qp) ql))
    exact zero
  intro side y
  obtain ⟨d,yd⟩ := (particle_span w kc two three (row e) y).1
  obtain ⟨h,yh⟩ := (particle_span w kc two three (row f) y).1
  obtain ⟨C',pc,prod,all⟩ := prepare y d h yd yh
  have use := read (particle_section_aligned w kc (row e) yd)
    (particle_section_aligned w kc (row f) yh) pc (all C' pc prod)
  refine ⟨C',prod,?_⟩
  rcases side with ⟨ql,zero⟩|⟨qp,zero⟩
  · exact use.2.1 q ql (particle_section_single w kc two three (row f) yh (zero y))
  exact use.2.2 q qp (particle_section_single w kc two three (row e) yd (zero y))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeFrame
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

/-- Compare the census on every first slice with both critical gains,
    and distinguish simultaneous transport from a fixed reference. -/
theorem particle_probe_frame (w : rw_marked Q e o f M D₀ P)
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
    (prod : am_mul Q e o m n e) (me : ¬ SameRow Q m e) (ne : ¬ SameRow Q n e) (diff : ¬ SameRow Q m n)
    (apart : ¬ SameRow Q p l) :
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
      let cycle := fun (H' I' J' : X → X → Prop) =>
        PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
        SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
      let read := fun (H' I' J' : X → X → Prop) =>
        TableAction K (AreaOutput Q e o f H') ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
      let change := fun (T' R' U' : X → X → Prop) =>
        ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)
      let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
        ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
          CensusGain Q e o K R' S' C' q
      let probe := measure F' R' S'
      let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
      let one := fun (Φ : X → X → X → Prop) (D' : X → X → Prop) =>
        ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o D' H' x)) ∧
          ∀ J', PowerSpace Q e o K r J' →
            (∀ x, Equivalent (Φ x) (OuterReading Q e o D' J' x)) → Equivalent H' J'
      let moved := fun (T' U' V' W' Z' : X → X → Prop) =>
        TableAction K U' ∧ TableAction L U' ∧ TableAction K V' ∧ TableAction L V' ∧
        change T' R' U' ∧ change T' S' V' ∧
        (∀ u v, U' u v ↔ V' v u) ∧
        (∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) ∧
        PairResolution Q e o W' Z' ∧ PowerSpace Q e o K e W' ∧ PowerSpace Q e o K e Z' ∧
        SectionMove T' W' F' ∧ SectionMove T' Z' G' ∧
        MotionGain Q e o U' W' a ∧ MotionGain Q e o U' Z' b
      ¬ Equivalent R' S' ∧
      (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
        ¬ SameRow Q i k) ∧
      (∀ Φ, Coupling Q e o t K Φ → live Φ →
        (∀ q, probe Φ q ↔
          (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o)) ∧
        (probe Φ l ↔ one Φ F') ∧ (probe Φ p ↔ one Φ G') ∧
        (probe Φ l ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) a) ∧
        (probe Φ p ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) b) ∧
        (∀ q u, probe Φ q → probe Φ u → SameRow Q q u)) ∧
      (∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
        (∀ x y, R' x y → ∀ z, Φ y x z ↔ Ψ y x z) →
        (∀ x y, S' x y → ∀ z, Φ y x z ↔ Ψ y x z) →
        ∀ x, Equivalent (Φ x) (Ψ x)) ∧
      (∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ → live Φ → live Ψ →
        (∀ x z, Φ x x z ↔ Ψ x x z) → ∀ q, probe Φ q → probe Ψ q →
          ∀ x, Equivalent (Φ x) (Ψ x)) ∧
      (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
        Coupling Q e o t K (OuterReading Q e o F' H') ∧ live (OuterReading Q e o F' H') ∧
        Coupling Q e o t K (OuterReading Q e o G' H') ∧ live (OuterReading Q e o G' H') ∧
        (∀ q, probe (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
        (∀ q, probe (OuterReading Q e o G' H') q ↔ SameRow Q q p)) ∧
      (∃ Φ Ψ, Coupling Q e o t K Φ ∧ Coupling Q e o t K Ψ ∧ live Φ ∧ live Ψ ∧
        (∀ x z, Φ x x z ↔ Ψ x x z) ∧ Φ x x e ∧ Ψ x x e ∧
        Φ e x e ∧ ¬ Ψ e x e ∧ Ψ f x e ∧ ¬ Φ f x e ∧ probe Φ l ∧ probe Ψ p) ∧
      (∀ T', TableAction K T' →
        (∃ U' V' W' Z', moved T' U' V' W' Z') ∧
        ∀ U' V' W' Z', moved T' U' V' W' Z' →
          (W' f o ↔ Equivalent U' R') ∧ (W' e o ↔ Equivalent U' S') ∧
          (Z' f o ↔ Equivalent U' S') ∧ (Z' e o ↔ Equivalent U' R') ∧
          (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
            Coupling Q e o t K (OuterReading Q e o W' H') ∧ live (OuterReading Q e o W' H') ∧
            Coupling Q e o t K (OuterReading Q e o Z' H') ∧ live (OuterReading Q e o Z' H') ∧
            (∀ q, probe (OuterReading Q e o W' H') q ↔
              (SameRow Q q l ∧ Equivalent U' R') ∨ (SameRow Q q p ∧ Equivalent U' S')) ∧
            (∀ q, probe (OuterReading Q e o Z' H') q ↔
              (SameRow Q q l ∧ Equivalent U' S') ∨ (SameRow Q q p ∧ Equivalent U' R'))) ∧
          ∀ D', PowerSpace Q e o K r D' → (∃ x z, D' x z ∧ ¬ SameRow Q z o) →
            ∃ H', PowerSpace Q e o K r H' ∧ SectionMove T' D' H' ∧
              (∀ x y u v, T' x u → T' y v → ∀ z,
                (OuterReading Q e o W' D' x y z ↔ OuterReading Q e o F' H' u v z) ∧
                (OuterReading Q e o Z' D' x y z ↔ OuterReading Q e o G' H' u v z)) ∧
              (∀ q, measure W' U' V' (OuterReading Q e o W' D') q ↔ SameRow Q q l) ∧
              (∀ q, measure W' U' V' (OuterReading Q e o Z' D') q ↔ SameRow Q q p)) ∧
      (∃ T' U' V' W' Z', TableAction K T' ∧ moved T' U' V' W' Z' ∧ Equivalent U' R') ∧
      (∃ T' U' V' W' Z', TableAction K T' ∧ moved T' U' V' W' Z' ∧ Equivalent U' S') ∧
      ∀ H' I' J', cycle H' I' J' → read H' I' J' →
        ∃ U' V' W' Z', moved (AreaOutput Q e o f H') U' V' W' Z' ∧
          ¬ Equivalent U' R' ∧ ¬ Equivalent U' S' ∧
          (∃ i j k b c s, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e ∧
            W' e j ∧ Z' e b ∧ W' f c ∧ Z' f s ∧ IntrinsicSum Q j s o ∧
            (∃ u, am_mul Q e o r i u ∧ IntrinsicSum Q u b o) ∧ am_mul Q e o r k c ∧
            ¬ W' e o ∧ ¬ Z' e o) ∧
          ∀ D', PowerSpace Q e o K r D' → (∃ y z, D' y z ∧ ¬ SameRow Q z o) →
            (¬ ∃ q, probe (OuterReading Q e o W' D') q) ∧
            (¬ ∃ q, probe (OuterReading Q e o Z' D') q) ∧
            (∀ q, measure W' U' V' (OuterReading Q e o W' D') q ↔ SameRow Q q l) ∧
            (∀ q, measure W' U' V' (OuterReading Q e o Z' D') q ↔ SameRow Q q p) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,actions⟩ :=
    particle_coupling_basis w kc lp two three four neg opp ph tp tl rl gap roots
  have select := particle_coupling_select w kc two three mm prod me ne diff actions
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,_,_,
    witness,equation,_,_,_,general⟩ :=
    particle_covariance_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' sum aa bb mn mm nn prod me ne diff
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,?_⟩
  intro cycle read change measure probe live one moved
  have ax := particle_line_unit_product w kc two three pa.1 ff hf.2.2 hf.2.2
  have bx := particle_line_unit_product w kc two three pb.1 fg hf.2.2 hg.2.2
  have ar := particle_trace_gain_add w
    (particle_trace_gain_product w kc two three hf.1.1 hf.1.1 ff fr fr aa)
    (particle_trace_gain_product w kc two three hf.1.1 hf.1.1 ff fs fs bb) mn
  have br := (particle_joint_peak w kc lp two three neg opp test.1 dual.1 back inv).1 B' pb.1
  have ng : ¬ SameRow Q g r := fun same =>
    (particle_trace_distinct w two three neg opp).1 (am_rev same)
  have checked : ∀ Φ, Coupling Q e o t K Φ → live Φ →
      ∀ q, probe Φ q ↔
        (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o) :=
    fun _ c active => particle_probe_classify w kc lp two three four neg tl tp test.1 dual.1 ng
      select first second hf.1 ff fg pa pb ax bx ar (br.mpr test.2.1) apart c active
  obtain ⟨cases,unique,rows,collision⟩ :=
    particle_probe_read w kc lp two three four select first second hf.1 hg.1 hf.2.1 hg.2.1
      hf.2.2 hg.2.2 pa pb ff fg ph test.1 fr gr apart checked
  have shifted : ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
      (∀ x y, R' x y → ∀ z, Φ y x z ↔ Ψ y x z) →
      (∀ x y, S' x y → ∀ z, Φ y x z ↔ Ψ y x z) → ∀ x, Equivalent (Φ x) (Ψ x) :=
    fun _ _ c d => particle_probe_shift w kc lp two three four select first second hf.2.1 hg.2.1
      hf.1 hg.1 ph test.1 dual.1 fr gr back c d
  have all : (∀ T', TableAction K T' →
      (∃ U' V' W' Z', moved T' U' V' W' Z') ∧
      ∀ U' V' W' Z', moved T' U' V' W' Z' →
        (W' f o ↔ Equivalent U' R') ∧ (W' e o ↔ Equivalent U' S') ∧
        (Z' f o ↔ Equivalent U' S') ∧ (Z' e o ↔ Equivalent U' R') ∧
        (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
          Coupling Q e o t K (OuterReading Q e o W' H') ∧ live (OuterReading Q e o W' H') ∧
          Coupling Q e o t K (OuterReading Q e o Z' H') ∧ live (OuterReading Q e o Z' H') ∧
          (∀ q, probe (OuterReading Q e o W' H') q ↔
            (SameRow Q q l ∧ Equivalent U' R') ∨ (SameRow Q q p ∧ Equivalent U' S')) ∧
          (∀ q, probe (OuterReading Q e o Z' H') q ↔
            (SameRow Q q l ∧ Equivalent U' S') ∨ (SameRow Q q p ∧ Equivalent U' R'))) ∧
        ∀ D', PowerSpace Q e o K r D' → (∃ x z, D' x z ∧ ¬ SameRow Q z o) →
          ∃ H', PowerSpace Q e o K r H' ∧ SectionMove T' D' H' ∧
            (∀ x y u v, T' x u → T' y v → ∀ z,
              (OuterReading Q e o W' D' x y z ↔ OuterReading Q e o F' H' u v z) ∧
              (OuterReading Q e o Z' D' x y z ↔ OuterReading Q e o G' H' u v z)) ∧
            (∀ q, measure W' U' V' (OuterReading Q e o W' D') q ↔ SameRow Q q l) ∧
            (∀ q, measure W' U' V' (OuterReading Q e o Z' D') q ↔ SameRow Q q p)) := by
    intro T' kt
    constructor
    · obtain ⟨U',V',ku,lu,kv,lv,pass,other,_,_,inverse,add,_,weights,_⟩ := general T' kt
      obtain ⟨W',Z',_,_,resolve,pw,pz,_,_,wf,zg,_,_,_,_,wu,zu,_⟩ := weights
      exact ⟨U',V',W',Z',ku,lu,kv,lv,pass,other,inverse,add,resolve,pw,pz,wf,zg,wu,zu⟩
    rintro U' V' W' Z' ⟨ku,_,_,_,pass,other,_,_,resolve,pw,pz,wf,zg,wu,zu⟩
    obtain ⟨af,ae,bf,be,classify⟩ := particle_probe_motion w kc lp two three select
      first second hf.1 hg.1 ph test.1 dual.1 fr gr fs gs checked resolve pw pz ku wu zu
    refine ⟨af,ae,bf,be,classify,?_⟩
    apply particle_probe_restore w kc lp kt pass other wf zg
    intro H' power active
    exact (rows H' power active).2.2.2.2
  refine ⟨?_,witness,cases,shifted,unique,rows,collision,all,?_,?_,?_⟩
  · intro same
    obtain ⟨i,yi,_⟩ := ap_total w y e
    have fy := (first y i).mpr yi
    have ai := fr _ _ _ _ xy hf.2.2 fy
    have bi := fs _ _ _ _ ((same _ _).mp xy) hf.2.2 fy
    exact (particle_factor_six w ph).2.2.2.1 (particle_action_cancel w (am_one_live w) ai bi)
  · obtain ⟨U',V',W',Z',moving⟩ := (all _ test.1).1
    refine ⟨R',U',V',W',Z',test.1,moving,((all _ test.1).2 _ _ _ _ moving).1.mp ?_⟩
    obtain ⟨v,fv⟩ := test.1.total f
    have fo := (first f o).mpr (ap_swap w (particle_primitive_basis w).2.2.2 am_star_zero)
    obtain ⟨c,vc,_⟩ := ap_total w v e
    have fc := (first _ _).mpr vc
    have co := (am_zero w (fr f v o c fv fo fc)).mpr (.inr am_refl)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,wf,_⟩ := moving
    exact (wf fv o).mpr (particle_section_rows w kc hf.1.1 fc co)
  · obtain ⟨_,_,_,_,_,_,_,T',kt,_,ef,_⟩ :=
      particle_primitive_swap w kc lp (particle_primitive_basis w) first second
    obtain ⟨U',V',W',Z',moving⟩ := (all _ kt).1
    refine ⟨T',U',V',W',Z',kt,moving,((all _ kt).2 _ _ _ _ moving).2.1.mp ?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,wf,_⟩ := moving
    exact (wf ef o).mpr ((first f o).mpr (ap_swap w (particle_primitive_basis w).2.2.2 am_star_zero))
  intro H' I' J' orbit hit
  obtain ⟨i,j,k,ei,fk,mean,jz,_,length⟩ := (equation _ _ _ orbit).mp hit
  have mixed := particle_cyclic_mixed w two three neg mn row left right
    (particle_cyclic_mean w kc lp two three neg test.1 dual.1 back xy xz).1
  have fit := particle_shared_fit w kc two three mixed orbit.1 ei fk mean
  obtain ⟨U',V',W',Z',moving⟩ := (all _ hit.1).1
  obtain ⟨_,we,_,ze,fixed,carry⟩ := (all _ hit.1).2 _ _ _ _ moving
  have copy := moving
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,wf,zg,_⟩ := copy
  obtain ⟨i',j',k',b',c',s',hi,hk,avg,scale,ew,ez,fw,fz,js,twice,rc,nw,nz⟩ :=
    particle_probe_mix w kc two three first second orbit.1 ei fk mean jz length fit wf zg
  have nr : ¬ Equivalent U' R' := fun eq => nz (ze.mpr eq)
  have ns : ¬ Equivalent U' S' := fun eq => nw (we.mpr eq)
  refine ⟨U',V',W',Z',moving,nr,ns,
    ⟨i',j',k',b',c',s',hi,hk,avg,scale,ew,ez,fw,fz,js,twice,rc,nw,nz⟩,?_⟩
  intro D' power active
  obtain ⟨_,_,_,_,wf',zg'⟩ := fixed D' power active
  obtain ⟨_,_,_,_,restW,restZ⟩ := carry D' power active
  refine ⟨?_,?_,restW,restZ⟩
  · rintro ⟨q,value⟩
    rcases (wf' q).mp value with ⟨_,eq⟩|⟨_,eq⟩
    · exact nr eq
    exact ns eq
  rintro ⟨q,value⟩
  rcases (zg' q).mp value with ⟨_,eq⟩|⟨_,eq⟩
  · exact ns eq
  exact nr eq

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleProbeReturn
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

/-- The fixed-reference census and the critical motion on full tables. -/
theorem particle_probe_return (given : (∃ x y, Q x y) ∧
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
          let cycle := fun (H' I' J' : X → X → Prop) =>
            PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
            SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
          let read := fun (H' I' J' : X → X → Prop) =>
            TableAction K (AreaOutput Q e o f H') ∧
            ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
          let change := fun (T' R' U' : X → X → Prop) =>
            ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)
          let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
            ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
              CensusGain Q e o K R' S' C' q
          let probe := measure F' R' S'
          let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
          let one := fun (Φ : X → X → X → Prop) (D' : X → X → Prop) =>
            ∃ H', PowerSpace Q e o K r H' ∧ (∀ x, Equivalent (Φ x) (OuterReading Q e o D' H' x)) ∧
              ∀ J', PowerSpace Q e o K r J' →
                (∀ x, Equivalent (Φ x) (OuterReading Q e o D' J' x)) → Equivalent H' J'
          let moved := fun (T' U' V' W' Z' : X → X → Prop) =>
            TableAction K U' ∧ TableAction L U' ∧ TableAction K V' ∧ TableAction L V' ∧
            change T' R' U' ∧ change T' S' V' ∧
            (∀ u v, U' u v ↔ V' v u) ∧
            (∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) ∧
            PairResolution Q e o W' Z' ∧ PowerSpace Q e o K e W' ∧ PowerSpace Q e o K e Z' ∧
            SectionMove T' W' F' ∧ SectionMove T' Z' G' ∧
            MotionGain Q e o U' W' a ∧ MotionGain Q e o U' Z' b
          ¬ Equivalent R' S' ∧
          (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
            ¬ SameRow Q i k) ∧
          (∀ Φ, Coupling Q e o t K Φ → live Φ →
            (∀ q, probe Φ q ↔
              (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o)) ∧
            (probe Φ l ↔ one Φ F') ∧ (probe Φ p ↔ one Φ G') ∧
            (probe Φ l ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) a) ∧
            (probe Φ p ↔ ∀ y, MotionGain Q e o R' (fun x z => Φ x y z) b) ∧
            (∀ q u, probe Φ q → probe Φ u → SameRow Q q u)) ∧
          (∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
            (∀ x y, R' x y → ∀ z, Φ y x z ↔ Ψ y x z) →
            (∀ x y, S' x y → ∀ z, Φ y x z ↔ Ψ y x z) →
            ∀ x, Equivalent (Φ x) (Ψ x)) ∧
          (∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ → live Φ → live Ψ →
            (∀ x z, Φ x x z ↔ Ψ x x z) → ∀ q, probe Φ q → probe Ψ q →
              ∀ x, Equivalent (Φ x) (Ψ x)) ∧
          (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
            Coupling Q e o t K (OuterReading Q e o F' H') ∧ live (OuterReading Q e o F' H') ∧
            Coupling Q e o t K (OuterReading Q e o G' H') ∧ live (OuterReading Q e o G' H') ∧
            (∀ q, probe (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
            (∀ q, probe (OuterReading Q e o G' H') q ↔ SameRow Q q p)) ∧
          (∃ Φ Ψ, Coupling Q e o t K Φ ∧ Coupling Q e o t K Ψ ∧ live Φ ∧ live Ψ ∧
            (∀ x z, Φ x x z ↔ Ψ x x z) ∧ Φ x x e ∧ Ψ x x e ∧
            Φ e x e ∧ ¬ Ψ e x e ∧ Ψ f x e ∧ ¬ Φ f x e ∧ probe Φ l ∧ probe Ψ p) ∧
          (∀ T', TableAction K T' →
            (∃ U' V' W' Z', moved T' U' V' W' Z') ∧
            ∀ U' V' W' Z', moved T' U' V' W' Z' →
              (W' f o ↔ Equivalent U' R') ∧ (W' e o ↔ Equivalent U' S') ∧
              (Z' f o ↔ Equivalent U' S') ∧ (Z' e o ↔ Equivalent U' R') ∧
              (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
                Coupling Q e o t K (OuterReading Q e o W' H') ∧ live (OuterReading Q e o W' H') ∧
                Coupling Q e o t K (OuterReading Q e o Z' H') ∧ live (OuterReading Q e o Z' H') ∧
                (∀ q, probe (OuterReading Q e o W' H') q ↔
                  (SameRow Q q l ∧ Equivalent U' R') ∨ (SameRow Q q p ∧ Equivalent U' S')) ∧
                (∀ q, probe (OuterReading Q e o Z' H') q ↔
                  (SameRow Q q l ∧ Equivalent U' S') ∨ (SameRow Q q p ∧ Equivalent U' R'))) ∧
              ∀ D', PowerSpace Q e o K r D' → (∃ x z, D' x z ∧ ¬ SameRow Q z o) →
                ∃ H', PowerSpace Q e o K r H' ∧ SectionMove T' D' H' ∧
                  (∀ x y u v, T' x u → T' y v → ∀ z,
                    (OuterReading Q e o W' D' x y z ↔ OuterReading Q e o F' H' u v z) ∧
                    (OuterReading Q e o Z' D' x y z ↔ OuterReading Q e o G' H' u v z)) ∧
                  (∀ q, measure W' U' V' (OuterReading Q e o W' D') q ↔ SameRow Q q l) ∧
                  (∀ q, measure W' U' V' (OuterReading Q e o Z' D') q ↔ SameRow Q q p)) ∧
          (∃ T' U' V' W' Z', TableAction K T' ∧ moved T' U' V' W' Z' ∧ Equivalent U' R') ∧
          (∃ T' U' V' W' Z', TableAction K T' ∧ moved T' U' V' W' Z' ∧ Equivalent U' S') ∧
          ∀ H' I' J', cycle H' I' J' → read H' I' J' →
            ∃ U' V' W' Z', moved (AreaOutput Q e o f H') U' V' W' Z' ∧
              ¬ Equivalent U' R' ∧ ¬ Equivalent U' S' ∧
              (∃ i j k b c s, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e ∧
                W' e j ∧ Z' e b ∧ W' f c ∧ Z' f s ∧ IntrinsicSum Q j s o ∧
                (∃ u, am_mul Q e o r i u ∧ IntrinsicSum Q u b o) ∧ am_mul Q e o r k c ∧
                ¬ W' e o ∧ ¬ Z' e o) ∧
              ∀ D', PowerSpace Q e o K r D' → (∃ y z, D' y z ∧ ¬ SameRow Q z o) →
                (¬ ∃ q, probe (OuterReading Q e o W' D') q) ∧
                (¬ ∃ q, probe (OuterReading Q e o Z' D') q) ∧
                (∀ q, measure W' U' V' (OuterReading Q e o W' D') q ↔ SameRow Q q l) ∧
                (∀ q, measure W' U' V' (OuterReading Q e o Z' D') q ↔ SameRow Q q p)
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
    particle_probe_frame w kc lp two three four neg opp ph bz norm tp tl rl gap roots td dp dl sum aa bb mg mm nn mn me ne dist diff⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_probe_return
