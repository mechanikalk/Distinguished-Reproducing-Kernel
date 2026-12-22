import InternalComponents

set_option autoImplicit false
set_option genInjectivity false

-- ParticleTogetherTest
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

/-- Apply each of the two motions to both inputs. Test a gain
    on the sum, leaving its value free. -/
def CoupledTrace (Q : X → X → Prop) (e o : X) (R' S' : X → X → Prop)
    (Φ : X → X → X → Prop) (q : X) : Prop :=
  ∀ x y u v p l a b c d, R' x u → R' y v → S' x p → S' y l →
    Φ x y a → Φ u v b → Φ p l c → IntrinsicSum Q b c d → am_mul Q e o q a d


/-- Read a two-input graph after moving both inputs together. -/
def CouplingMove (T' : X → X → Prop) (Ψ Φ : X → X → X → Prop) : Prop :=
  ∀ x y u v, T' x u → T' y v → ∀ z, Ψ x y z ↔ Φ u v z


theorem particle_together_row (w : rw_marked Q e o f M D₀ P)
    (tr : CoupledTrace Q e o R' S' Φ q) (row : SameRow Q q u) :
    CoupledTrace Q e o R' S' Φ u :=
  fun _ _ _ _ _ _ _ _ _ _ xr yr xs ys c d h s =>
    am_move w (tr _ _ _ _ _ _ _ _ _ _ xr yr xs ys c d h s) row am_refl am_refl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherDivide
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ : X → X → X → Prop}
variable {e o f r t : X}
variable {F' G' : X → X → Prop}

/-- The two diagonal zeros force the frame rows to contain the
    opposite linear factors. Exchange the frame for the first row
    so that the same quadratic division applies to both. -/
theorem particle_together_divide (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (test : Coupling Q e o t K Φ) (ee : Φ e e o) (ff : Φ f f o) :
    ∃ u v, SectionProduct Q e o G' (fun x c => ap_value Q e o x u c) (Φ e) ∧
      SectionProduct Q e o F' (fun x c => ap_value Q e o x v c) (Φ f) := by
  have rows := ((select Φ).mp test).2
  obtain ⟨v,fv⟩ := particle_factor_divide w kc two three (rows f) ff
  obtain ⟨_,_,_,_,_,_,_,T',kt,lt,ef,fe,_⟩ :=
    particle_primitive_swap w kc lp (particle_primitive_basis w) first second
  obtain ⟨H',ph,pull⟩ := particle_space_pull (particle_power_space w kc lp r) kt lt (rows e)
  obtain ⟨h,fh⟩ := particle_factor_divide w kc two three ph ((pull f e o fe).mpr ee)
  obtain ⟨u,hu⟩ := kt.total h
  refine ⟨u,v,?_,fun x a b c fa vb fc => fv x a b c ((first x a).mp fa) vb fc⟩
  intro x a b c ga ub ec
  obtain ⟨y,yx⟩ := kt.onto x
  have ye := (particle_primitive_move w kc lp kt ef y x yx a).mpr ((second x a).mp ga)
  have yh := (particle_primitive_move w kc lp kt hu y x yx b).mpr ub
  exact fh y a b c ye yh ((pull y x c yx).mpr ec)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherFour
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ : X → X → X → Prop}
variable {e o f r t : X}
variable {F' G' : X → X → Prop}
variable {u v : X}

/-- Vanishing on the first frame leaves a diagonal product of
    the two frame readings and one linear reading. Vanishing on
    a second frame with both coordinates live kills that last
    reading. No division is needed on the original axes. -/
theorem particle_together_four (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (test : Coupling Q e o t K Φ) (ee : Φ e e o) (ff : Φ f f o)
    (basis : PlaneFrame Q e o e u v)
    (fu : ¬ F' u o) (gu : ¬ G' u o) (fv : ¬ F' v o) (gv : ¬ G' v o)
    (uu : Φ u u o) (vv : Φ v v o) :
    ∀ x, Φ x x o := by
  obtain ⟨h,k,gh,fk⟩ := particle_together_divide w kc lp two three select first second test ee ff
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,hk⟩ := add h k
  have expand := particle_coupling_expand w kc lp two three select first second test
  have factor (x z : X) (hit : Φ x x z) :
      ∃ a b m l, F' x a ∧ G' x b ∧ am_mul Q e o a b m ∧
        ap_value Q e o x s l ∧ am_mul Q e o m l z := by
    obtain ⟨a,b,fa,gb,i,j,⟨p,xp,ai⟩,⟨q,xq,bj⟩,ij⟩ := (expand x x z).mp hit
    obtain ⟨m,ab,_⟩ := am_total w (ad_axis w ai) b
    obtain ⟨c,xc,_⟩ := ap_total w x h
    obtain ⟨d,xd,_⟩ := ap_total w x k
    obtain ⟨l,cd⟩ := add c d
    have mi := am_compose w ab (gh x b c p gb xc xp) ai
    have mj := am_compose w (aq_comm w ab (ad_axis w bj)) (fk x a d q fa xd xq) bj
    exact ⟨a,b,m,l,fa,gb,ab,ah_add_right w xc xd hk cd,particle_merge w cd mi mj ij⟩
  have vanish (x : X) (fx : ¬ F' x o) (gx : ¬ G' x o) (hit : Φ x x o) :
      ap_value Q e o s x o := by
    obtain ⟨a,b,m,l,fa,gb,ab,xl,ml⟩ := factor x o hit
    rcases (am_zero w ml).mp am_refl with mo|lo
    · rcases (am_zero w ab).mp mo with ao|bo
      · exact False.elim (fx ((first x o).mpr (ap_compat w ((first x a).mp fa) am_refl am_refl ao)))
      exact False.elim (gx ((second x o).mpr (ap_compat w ((second x b).mp gb) am_refl am_refl bo)))
    exact ap_swap w (ap_compat w xl am_refl am_refl lo) am_star_zero
  have so := frame_separates w basis (vanish u fu gu uu) (ap_zero w u)
    (vanish v fv gv vv) (ap_zero w v)
  intro x
  obtain ⟨z,xz⟩ := (particle_span w kc two three (test.2.1 x) x).1
  obtain ⟨_,_,_,_,_,_,_,xl,ml⟩ := factor x z xz
  have lo := ap_unique w xl (ap_compat w (ap_null w (ra_origin w) x) am_refl (am_rev so) am_refl)
  exact particle_section_rows w kc (test.2.1 x) xz ((am_zero w ml).mpr (.inr lo))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherPull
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

/-- Pull both inputs back. Coupling is preserved and every
    representative has the same output graph. -/
theorem particle_together_pull (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (kt : TableAction K T') (test : Coupling Q e o t K Φ) :
    ∃ Ψ, Coupling Q e o t K Ψ ∧ CouplingMove T' Ψ Φ ∧
      ∀ Θ, CouplingMove T' Θ Φ → ∀ x, Equivalent (Ψ x) (Θ x) := by
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have lt := (hs_same_group sol _).2.mp kt
  obtain ⟨Ω,paired,step,_⟩ := particle_coupling_pull w kc lp select T' kt lt Φ test
  obtain ⟨left,right⟩ := (select Ω).mp paired
  let Ψ := fun x y z => ∃ u, T' x u ∧ Ω u y z
  have col : ∀ y, PowerSpace Q e o K e (fun x z => Ψ x y z) ∧
      ∀ x u z, T' x u → (Ψ x y z ↔ Ω u y z) := by
    intro y
    have space := particle_power_space w kc lp e
    obtain ⟨H',ph,move⟩ := particle_space_pull space kt lt (left y)
    have same : Equivalent H' (fun x z => Ψ x y z) := by
      intro x z
      constructor
      · intro hz
        obtain ⟨u,xu⟩ := kt.total x
        exact ⟨u,xu,(move x u z xu).mp hz⟩
      rintro ⟨u,xu,uz⟩
      exact (move x u z xu).mpr uz
    exact ⟨space.2.2.1 _ _ ph same,fun x u z xu => (same x z).symm.trans (move x u z xu)⟩
  have pass : CouplingMove T' Ψ Φ := fun x y u v xu yv z =>
    ((col y).2 x u z xu).trans (step u y v z yv)
  refine ⟨Ψ,(select Ψ).mpr ⟨fun y => (col y).1,?_⟩,pass,?_⟩
  · intro x
    obtain ⟨u,xu⟩ := kt.total x
    exact (particle_power_space w kc lp r).2.2.1 _ _ (right u)
      (fun y z => ((col y).2 x u z xu).symm)
  intro Θ move x y z
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,yv⟩ := kt.total y
  exact (pass x y u v xu yv z).trans (move x y u v xu yv z).symm


theorem particle_together_move (kt : TableAction K T') (move : CouplingMove T' Ψ Φ) :
    ((∀ x, Ψ x x o) ↔ ∀ x, Φ x x o) ∧
    ((∃ x y a, Ψ x y a ∧ ¬ SameRow Q a o) ↔ ∃ x y a, Φ x y a ∧ ¬ SameRow Q a o) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h u
    obtain ⟨x,xu⟩ := kt.onto u
    exact (move x x u u xu xu o).mp (h x)
  · intro h x
    obtain ⟨u,xu⟩ := kt.total x
    exact (move x x u u xu xu o).mpr (h u)
  · rintro ⟨x,y,a,hit,live⟩
    obtain ⟨u,xu⟩ := kt.total x
    obtain ⟨v,yv⟩ := kt.total y
    exact ⟨u,v,a,(move x y u v xu yv a).mp hit,live⟩
  rintro ⟨u,v,a,hit,live⟩
  obtain ⟨x,xu⟩ := kt.onto u
  obtain ⟨y,yv⟩ := kt.onto v
  exact ⟨x,y,a,(move x y u v xu yv a).mpr hit,live⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherAxis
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

/-- At a critical eigenvector the two joint images both negate
    the reading. A unit trace there forces the diagonal entry to vanish. -/
theorem particle_together_axis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (kr : TableAction K R') (ks : TableAction K S')
    (label : ∀ y z, F' y z ↔ ap_value Q e o y x z)
    (fr : MotionGain Q e o R' F' a) (fs : MotionGain Q e o S' F' b)
    (test : Coupling Q e o t K Φ) (tr : CoupledTrace Q e o R' S' Φ e) :
    Φ x x o := by
  obtain ⟨u,xu⟩ := kr.total x
  obtain ⟨v,xv⟩ := ks.total x
  obtain ⟨d,xd⟩ := (particle_span w kc two three (test.2.1 x) x).1
  obtain ⟨i,ui⟩ := (particle_span w kc two three (test.2.1 u) u).1
  obtain ⟨j,vj⟩ := (particle_span w kc two three (test.2.1 v) v).1
  have scale := particle_alternating_order w kc lp two three select test
  have cube {a b u i : X} {T' : X → X → Prop} (pair : SixthPair Q e o a b)
      (kt : TableAction K T') (ft : MotionGain Q e o T' F' a) (xu : T' x u) (ui : Φ u u i) :
      am_mul Q e o g d i := by
    obtain ⟨m,aa,am⟩ := sixth_cube w pair neg
    have star := (particle_factor_six w pair).1
    have step := particle_factor_eigen w kc lp label kt star pair.2.2 ft xu
    have pow := rpow_succ (rpow_succ (rpow_one w (ad_axis w aa)) two aa) three am
    exact scale a (am_mul Q e o a) ⟨b,star,pair.2.2⟩ (fun _ _ => Iff.rfl)
      g pow x x u u d i step step xd ui
  obtain ⟨s,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have read := tr _ _ _ _ _ _ _ _ _ _ xu xu xv xv xd ui vj ij
  have ra := (an_axis w neg).1
  obtain ⟨p,hp,_⟩ := am_total w (an_sum_axis w ra ra (particle_trace_twice w neg two opp)) d
  have add := ad_right w (an_group w) (particle_trace_twice w neg two opp)
    (cube ph kr fr xu ui) (cube (sixth_reverse w ph) ks fs xv vj) hp
  rcases ro_cases w d with zero|live
  · exact particle_section_rows w kc (test.2.1 x) xd zero
  exact False.elim ((particle_trace_distinct w two three neg opp).2.1
    (particle_action_cancel w live (am_move w hp am_refl am_refl ((an_group w).single add ij)) read))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherTerm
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

/-- The product of the first reading at x and the opposite
    reading at y is fixed. Only the linear quotient at y changes. -/
theorem particle_together_term (w : rw_marked Q e o f M D₀ P)
    (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (pg : ∀ y, ∃ h, G' y h)
    (div : SectionProduct Q e o G' (fun y c => ap_value Q e o y t c) H')
    (xu : R' x u) (yv : R' y v) (xp : S' x p) (yl : S' y l)
    (vl : IntrinsicSum Q v l y)
    (fx : F' x i) (fu : F' u j) (fp : F' p k)
    (base : SectionScale Q e o i H' y d)
    (left : SectionScale Q e o j H' v h)
    (right : SectionScale Q e o k H' l n) : IntrinsicSum Q h n d := by
  obtain ⟨r,yr,ir⟩ := base
  obtain ⟨s,vs,js⟩ := left
  obtain ⟨m,lm,km⟩ := right
  obtain ⟨c,yc⟩ := pg y
  obtain ⟨q,vq⟩ := pg v
  obtain ⟨z,lz⟩ := pg l
  obtain ⟨D,ic,_⟩ := am_total w (ad_axis w ir) c
  have jq := aq_quad w ab ic (fr _ _ _ _ xu fx fu) (gr _ _ _ _ yv yc vq) am_one_left
  have kz := aq_quad w (am_reverse w ab) ic (fs _ _ _ _ xp fx fp) (gs _ _ _ _ yl yc lz) am_one_left
  obtain ⟨U,vu,_⟩ := ap_total w v t
  obtain ⟨V,lv,_⟩ := ap_total w l t
  obtain ⟨W,uv⟩ := (an_group w).reversible.toProbeSum.total U V
  exact ag_distrib w uv (am_compose w jq (div _ _ _ _ vq vu vs) js)
    (am_compose w kz (div _ _ _ _ lz lv lm) km)
    (am_compose w ic (div _ _ _ _ yc (ap_add w vu lv vl uv) yr) ir)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherSingle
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

/-- The entire comparison in a single frame is equivalent to
    vanishing on its two marked diagonal entries. -/
theorem particle_together_single (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b) (kr : TableAction K R') (ks : TableAction K S')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (test : Coupling Q e o t K Φ) :
    CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o := by
  constructor
  · intro tr
    exact ⟨particle_together_axis w kc lp two three select neg opp ph kr ks first fr fs test tr,
      particle_together_axis w kc lp two three select neg opp (sixth_reverse w ph) kr ks second gr gs test tr⟩
  rintro ⟨ee,ff⟩ x y u v p l c d i j xu yv xp yl xy uv pl di
  obtain ⟨m,n,gm,fn⟩ := particle_together_divide w kc lp two three select first second test ee ff
  have pf : ∀ x, ∃ a, F' x a := by
    intro x
    obtain ⟨a,xa,_⟩ := ap_total w x e
    exact ⟨a,(first x a).mpr xa⟩
  have pg : ∀ x, ∃ a, G' x a := by
    intro x
    obtain ⟨a,xa,_⟩ := ap_total w x f
    exact ⟨a,(second x a).mpr xa⟩
  have expand := particle_coupling_expand w kc lp two three select first second test
  obtain ⟨_,_,fx,gx,_,_,h₁,h₂,h₃⟩ := (expand x y c).mp xy
  obtain ⟨_,_,fu,gu,_,_,k₁,k₂,k₃⟩ := (expand u v d).mp uv
  obtain ⟨_,_,fp,gp,_,_,p₁,p₂,p₃⟩ := (expand p l i).mp pl
  have vl := back y v l yv yl
  have ga := particle_together_term w ph.2.2 fr gr fs gs pg gm xu yv xp yl vl fx fu fp h₁ k₁ p₁
  have gb := particle_together_term w (am_reverse w ph.2.2) gr fr gs fs pf fn xu yv xp yl vl gx gu gp h₂ k₂ p₂
  exact am_move w am_one_left am_refl am_refl
    ((an_group w).single h₃ (raq_medial w k₃ p₃ ga gb di))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherCompare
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

/-- Whenever both axes are mixed, unit return before and after
    the motion tests precisely the whole diagonal. -/
theorem particle_together_compare (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (once : ∀ Φ, Coupling Q e o t K Φ →
      (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o))
    (kt : TableAction K T')
    (mix : ∀ u v, T' e u → T' f v → ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o)
    (c : Coupling Q e o t K Φ) (d : Coupling Q e o t K Ψ) (move : CouplingMove T' Ψ Φ) :
    CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o := by
  constructor
  · rintro ⟨one,next⟩
    obtain ⟨ee,ff⟩ := (once Φ c).mp one
    obtain ⟨gg,hh⟩ := (once Ψ d).mp next
    obtain ⟨u,eu⟩ := kt.total e
    obtain ⟨v,fv⟩ := kt.total f
    obtain ⟨fu,gu,fv',gv⟩ := mix _ _ eu fv
    have basis := particle_primitive_basis w
    have lin := hs_action_linear w kc lp kt
    have marked : PlaneFrame Q e o e u v := ⟨basis.1,lin.1 eu eu basis.2.1,
      lin.1 fv fv basis.2.2.1,lin.1 eu fv basis.2.2.2⟩
    exact particle_together_four w kc lp two three select first second c ee ff marked fu gu fv' gv
      ((move e e u u eu eu o).mp gg) ((move f f v v fv fv o).mp hh)
  intro blank
  have after := (particle_together_move (o:=o) (Q:=Q) kt move).1.mpr blank
  exact ⟨(once Φ c).mpr ⟨blank e,blank f⟩,(once Ψ d).mpr ⟨after e,after f⟩⟩


/-- The test in one mixed frame is as strong as testing every
    simultaneous change together with the original frame. -/
theorem particle_together_all (w : rw_marked Q e o f M D₀ P)
    (once : ∀ Φ, Coupling Q e o t K Φ →
      (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o))
    (kt : TableAction K T')
    (c : Coupling Q e o t K Φ) (d : Coupling Q e o t K Ψ) (move : CouplingMove T' Ψ Φ)
    (compare : CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ q ↔
      SameRow Q q e ∧ ∀ x, Φ x x o) :
    (CoupledTrace Q e o R' S' Φ q ∧
      ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
        CoupledTrace Q e o R' S' Θ q) ↔ SameRow Q q e ∧ ∀ x, Φ x x o := by
  constructor
  · rintro ⟨one,all⟩
    exact compare.mp ⟨one,all _ _ kt d move⟩
  rintro ⟨eq,blank⟩
  refine ⟨particle_together_row w ((once Φ c).mpr ⟨blank e,blank f⟩) (am_rev eq),?_⟩
  intro U' Θ ku ok step
  have after := (particle_together_move (Q:=Q) (o:=o) ku step).1.mpr blank
  exact particle_together_row w ((once Θ ok).mpr ⟨after e,after f⟩) (am_rev eq)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherPair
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

/-- First determine the two independently tested gains. Membership
    in the resulting two-frame family is equivalent to unit return
    under every simultaneous change, even those changing signed area. -/
theorem particle_together_pair (w : rw_marked Q e o f M D₀ P)
    (once : ∀ Φ, Coupling Q e o t K Φ →
      (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o))
    (kt : TableAction K T')
    (c : Coupling Q e o t K Φ) (d : Coupling Q e o t K Ψ) (move : CouplingMove T' Ψ Φ)
    (compare : CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o)
    (common : ∀ q, CoupledTrace Q e o R' S' Φ q → CoupledTrace Q e o R' S' Ψ q → SameRow Q q e)
    (force : ∀ q s, CoupledTrace Q e o R' S' Φ q → CoupledTrace Q e o R' S' Ψ s →
      SameRow Q q e ∧ SameRow Q s e) :
    (∀ q s, CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ s ↔
      SameRow Q q e ∧ SameRow Q s e ∧ ∀ x, Φ x x o) ∧
    (∀ q, (CoupledTrace Q e o R' S' Φ q ∧
      ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
        CoupledTrace Q e o R' S' Θ q) ↔ SameRow Q q e ∧ ∀ x, Φ x x o) := by
  have pair : ∀ q s, CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ s ↔
      SameRow Q q e ∧ SameRow Q s e ∧ ∀ x, Φ x x o := by
    intro q s
    constructor
    · rintro ⟨l,r⟩
      obtain ⟨qe,se⟩ := force q s l r
      exact ⟨qe,se,compare.mp ⟨particle_together_row w l qe,particle_together_row w r se⟩⟩
    rintro ⟨qe,se,blank⟩
    obtain ⟨l,r⟩ := compare.mpr blank
    exact ⟨particle_together_row w l (am_rev qe),particle_together_row w r (am_rev se)⟩
  refine ⟨pair,?_⟩
  intro q
  apply particle_together_all w once kt c d move
  constructor
  · rintro ⟨l,r⟩
    have qe := common q l r
    exact ⟨qe,compare.mp ⟨particle_together_row w l qe,particle_together_row w r qe⟩⟩
  rintro ⟨qe,blank⟩
  obtain ⟨l,r⟩ := compare.mpr blank
  exact ⟨particle_together_row w l (am_rev qe),particle_together_row w r (am_rev qe)⟩


/-- Neither test is dispensable. The second witness is the original
    one read after the inverse motion. -/
theorem particle_together_separate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (kt : TableAction K T')
    (c : Coupling Q e o t K Φ)
    (hit : Φ x x e) (one : CoupledTrace Q e o R' S' Φ e)
    (compare : ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ → CouplingMove T' Ψ Φ →
      (CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o)) :
    (∃ Ψ, Coupling Q e o t K Ψ ∧ CouplingMove T' Ψ Φ ∧ ¬ CoupledTrace Q e o R' S' Ψ e) ∧
    (∃ Ψ, Coupling Q e o t K Ψ ∧ CouplingMove T' Φ Ψ ∧ ¬ CoupledTrace Q e o R' S' Ψ e) := by
  have nonzero : ¬ ∀ u, Φ u u o := fun blank =>
    am_one_live w (particle_section_single w kc two three (c.2.1 x) hit (blank x))
  obtain ⟨Ψ,d,move,_⟩ := particle_together_pull w kc lp select kt c
  obtain ⟨Θ,h,back,_⟩ := particle_together_pull w kc lp select (hs_action_reverse kt) c
  have rev : CouplingMove T' Φ Θ := fun x y u v xu yv z => (back u v x y xu yv z).symm
  exact ⟨⟨Ψ,d,move,fun second => nonzero ((compare Φ Ψ c d move).mp ⟨one,second⟩)⟩,
    ⟨Θ,h,rev,fun first => nonzero ((particle_together_move (Q:=Q) (o:=o) kt rev).1.mpr
      ((compare Θ Φ h c rev).mp ⟨first,one⟩))⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherRotate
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

/-- Transport the product equation once around the cycle.
    Moving back through S supplies the last output with its actual name. -/
theorem particle_together_rotate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kr : TableAction K R') (ks : TableAction K S') (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v a, R' x u → R' y v → wa Q e f o x y a → wa Q e f o u v a)
    (dual : ∀ x y u v a, S' x u → S' y v → wa Q e f o x y a → wa Q e f o u v a)
    (pi : PowerSpace Q e o K r I')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (kh : TableAction K (AreaOutput Q e o f H'))
    (uv : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p) :
    TableAction K (AreaOutput Q e o f I') ∧
    ∀ x u p, AreaOutput Q e o f J' x u → AreaOutput Q e o f I' u p → AreaOutput Q e o f H' x p := by
  refine ⟨(particle_turns_cycle w kc lp two three kr ks inv area pi ih kh).1,?_⟩
  intro x u p xu up
  obtain ⟨y,xy⟩ := kr.total x
  obtain ⟨v,uv'⟩ := kr.total u
  obtain ⟨q,pq⟩ := kr.total p
  have yv := particle_closure_move w kc lp kr ks inv area ji xy uv' xu
  have vq := particle_closure_move w kc lp kr ks inv area ih uv' pq up
  have back : SectionMove S' J' H' := fun {x y} s z => (hj ((inv y x).mpr s) z).symm
  exact particle_closure_move w kc lp ks kr (fun x y => (inv y x).symm) dual back
    ((inv x y).mp xy) ((inv p q).mp pq) (uv y v q yv vq)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherOdd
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

/-- Reversing both inputs simultaneously changes the sign of the
    output. The first and second degrees come from the coupling test. -/
theorem particle_together_odd (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (neg : IntrinsicSum Q e g o)
    (c : Coupling Q e o t K Φ)
    (xu : IntrinsicSum Q x u o) (yv : IntrinsicSum Q y v o)
    (xy : Φ x y a) (uv : Φ u v b) : IntrinsicSum Q a b o := by
  have gg := sign_unit w neg
  have rg := ad_axis w gg
  have pow := rpow_succ (rpow_succ (rpow_one w rg) two gg) three (am_one_right w rg)
  have gain := particle_alternating_order w kc lp two three select c
    g (am_mul Q e o g) ⟨g,an_self w neg,gg⟩ (fun _ _ => Iff.rfl) g pow
  exact (an_left w neg).mp (gain x y u v a b (sign_mul w neg xu) (sign_mul w neg yv) xy uv)


/-- Consecutive trace equations include one opposite pair. The sum
    of the two adjacent readings is consequently fixed by the gain.
    If the gain differs from the unit, that sum must vanish. -/
theorem particle_together_cancel (w : rw_marked Q e o f M D₀ P)
    (ne : ¬ SameRow Q q e)
    (ha : am_mul Q e o q a i) (hb : am_mul Q e o q b j)
    (bc : IntrinsicSum Q b c i) (da : IntrinsicSum Q d a j)
    (cd : IntrinsicSum Q c d o) : IntrinsicSum Q a b o := by
  have add := (an_group w).reversible.toProbeSum
  obtain ⟨m,ab⟩ := add.total a b
  obtain ⟨l,ij⟩ := add.total i j
  have qm := particle_merge w ab ha hb ij
  have ml := (an_group w).single (add.zero (ra_origin w) m).1
    (raq_medial w (an_swap w bc) da cd (an_swap w ab) ij)
  rcases ro_cases w m with mo|live
  · exact (ag_rows w am_refl am_refl mo).mp ab
  exact False.elim (ne (particle_action_cancel w live qm
    (am_move w am_one_left am_refl am_refl ml)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherMinus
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

/-- Apply the trace test first at a pair and then at its forward
    image. The backward image is opposite to the second forward
    image, so any gain other than the unit forces a sign change. -/
theorem particle_together_minus (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (neg : IntrinsicSum Q e g o)
    (split : SplitMotion Q K B' R') (ks : TableAction K S')
    (inv : ∀ u v, R' u v ↔ S' v u)
    (c : Coupling Q e o t K Φ)
    (tr : CoupledTrace Q e o R' S' Φ q) (ne : ¬ SameRow Q q e) :
    ∀ x y u v a b, R' x u → R' y v → Φ x y a → Φ u v b → IntrinsicSum Q a b o := by
  obtain ⟨T',kt,back⟩ := split.2.2
  have undo := particle_factor_inverse w kc lp split.1 kt back
  have step : ∀ x y z, R' x y → R' y z → IntrinsicSum Q x z y :=
    fun x y z xy yz => an_swap w (back y z x yz ((undo x y).mp xy))
  intro x y u v a b xu yv xa ub
  obtain ⟨p,xp⟩ := ks.total x
  obtain ⟨l,yl⟩ := ks.total y
  obtain ⟨m,um⟩ := split.1.total u
  obtain ⟨n,vn⟩ := split.1.total v
  have pm := particle_factor_three w step ((inv p x).mpr xp) xu um
  have ln := particle_factor_three w step ((inv l y).mpr yl) yv vn
  obtain ⟨i,pi'⟩ := (particle_span w kc two three (c.2.1 p) l).1
  obtain ⟨j,mj⟩ := (particle_span w kc two three (c.2.1 m) n).1
  obtain ⟨s,bi⟩ := (an_group w).reversible.toProbeSum.total b i
  obtain ⟨t',ja⟩ := (an_group w).reversible.toProbeSum.total j a
  have qa := tr x y u v p l a b i s xu yv xp yl xa ub pi' bi
  have qb := tr u v m n x y b j a t' um vn ((inv x u).mp xu) ((inv y v).mp yv) ub mj xa ja
  exact particle_together_cancel w ne qa qb bi ja
    (particle_together_odd w kc lp two three select neg c pm ln pi' mj)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherCycle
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

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherFree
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

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherDouble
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

/-- A second pullback through the same area turn negates the
    coupling. The gain equation is unchanged under this negation. -/
theorem particle_together_double (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (neg : IntrinsicSum Q e g o)
    (kt : TableAction K T') (square : ∀ x u p, T' x u → T' u p → IntrinsicSum Q x p o)
    (c : Coupling Q e o t K Φ) (move : CouplingMove T' Ψ Φ)
    {Θ : X → X → X → Prop} (next : CouplingMove T' Θ Ψ)
    (tr : CoupledTrace Q e o R' S' Φ q) :
    CoupledTrace Q e o R' S' Θ q := by
  have flip (x y a b : X) (xa : Φ x y a) (xb : Θ x y b) : IntrinsicSum Q a b o := by
    obtain ⟨i,xi⟩ := kt.total x
    obtain ⟨j,yj⟩ := kt.total y
    obtain ⟨p,ip⟩ := kt.total i
    obtain ⟨v,jv⟩ := kt.total j
    exact particle_together_odd w kc lp two three select neg c (square _ _ _ xi ip)
      (square _ _ _ yj jv) xa ((move _ _ _ _ ip jv b).mp ((next _ _ _ _ xi yj b).mp xb))
  intro x y u v p l a b h d xu yv xp yl xa ub ph bh
  obtain ⟨i,xi⟩ := (particle_span w kc two three (c.2.1 x) y).1
  obtain ⟨j,uj⟩ := (particle_span w kc two three (c.2.1 u) v).1
  obtain ⟨k,pk⟩ := (particle_span w kc two three (c.2.1 p) l).1
  obtain ⟨s,jk⟩ := (an_group w).reversible.toProbeSum.total j k
  have gain := tr x y u v p l i j k s xu yv xp yl xi uj pk jk
  have sd := raq_neg_add w (flip _ _ _ _ uj ub) (flip _ _ _ _ pk ph) jk bh
  exact particle_trace_commute w gain (sign_mul w neg (flip _ _ _ _ xi xa)) (sign_mul w neg sd)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherIndependent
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

/-- Each measurement may use its own gain. Repeating the change of
    frame gives the sign reversal needed to run the argument backwards. -/
theorem particle_together_independent (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (split : SplitMotion Q K B' R') (ks : TableAction K S') (inv : ∀ u v, R' u v ↔ S' v u)
    (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (kh : TableAction K (AreaOutput Q e o f H'))
    (uv : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p)
    (c : Coupling Q e o t K Φ) (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (d : Coupling Q e o t K Ψ) (move : CouplingMove (AreaOutput Q e o f H') Ψ Φ)
    (left : CoupledTrace Q e o R' S' Φ q) (right : CoupledTrace Q e o R' S' Ψ s) :
    SameRow Q q e ∧ SameRow Q s e := by
  have area : ∀ x y u v i, R' x u → R' y v → wa Q e f o x y i → wa Q e f o u v i :=
    fun _ _ _ _ _ xu yv hit => particle_closure_area w first second fr gr ab xu yv hit
  have dual : ∀ x y u v i, S' x u → S' y v → wa Q e f o x y i → wa Q e f o u v i :=
    fun _ _ _ _ _ xu yv hit => particle_closure_area w first second fs gs (am_reverse w ab) xu yv hit
  obtain ⟨ki,vw⟩ := particle_together_rotate w kc lp two three split.1 ks inv area dual pi ih ji hj kh uv
  obtain ⟨kj,wu⟩ := particle_together_rotate w kc lp two three split.1 ks inv area dual pj ji hj ih ki vw
  have su := (particle_rotation_signs w kc two three neg ph pi pj ⟨kh,uv⟩ ⟨ki,vw⟩ ⟨kj,wu⟩).1
  have sv := (particle_rotation_signs w kc two three neg pi pj ph ⟨ki,vw⟩ ⟨kj,wu⟩ ⟨kh,uv⟩).1
  have sw := (particle_rotation_signs w kc two three neg pj ph pi ⟨kj,wu⟩ ⟨kh,uv⟩ ⟨ki,vw⟩).1
  have active := (particle_together_move (o:=o) (Q:=Q) kh move).2.mpr live
  obtain ⟨Θ,_,next,_⟩ := particle_together_pull w kc lp select kh d
  have twice := particle_together_double w kc lp two three select neg kh su c move next left
  exact ⟨particle_together_free w kc lp two three select neg split ks inv area ih ji hj kh ki kj
      vw wu sv sw c live move left right,
    particle_together_free w kc lp two three select neg split ks inv area ih ji hj kh ki kj
      vw wu sv sw d active next right twice⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherExclude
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

/-- A live coupling and its pullback by one exact area action
    cannot share a nonunit trace gain. The cycle carries U R to
    R V. A sign change in both tables therefore equates the U and V
    readings. Since W U = V and U is onto, W then fixes every reading.
    Its square reverses both inputs, contradicting a live value. -/
theorem particle_together_exclude (w : rw_marked Q e o f M D₀ P)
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
    (ih : SectionMove R' I' H')
    (kh : TableAction K (AreaOutput Q e o f H'))
    (kj : TableAction K (AreaOutput Q e o f J'))
    (wu : ∀ x u p, AreaOutput Q e o f H' x u → AreaOutput Q e o f J' u p →
      AreaOutput Q e o f I' x p)
    (square : ∀ x u p, AreaOutput Q e o f J' x u → AreaOutput Q e o f J' u p →
      IntrinsicSum Q x p o)
    (c : Coupling Q e o t K Φ) (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (d : Coupling Q e o t K Ψ) (move : CouplingMove (AreaOutput Q e o f H') Ψ Φ)
    (left : CoupledTrace Q e o R' S' Φ q)
    (right : CoupledTrace Q e o R' S' Ψ q) : SameRow Q q e := by
  have law := an_group w
  obtain ⟨h,qh⟩ := law.reversible.onto q e
  rcases ro_cases w h with ho|nh
  · exact (rc_add_zero w ho).mp qh
  have ne : ¬ SameRow Q q e := fun eq =>
    nh (law.cancel qh (law.reversible.toProbeSum.zero (ra_origin w) q).2 (am_rev eq))
  have reverseLeft := particle_together_minus w kc lp two three select neg split ks inv c left ne
  have reverseRight := particle_together_minus w kc lp two three select neg split ks inv d right ne
  have fixed : ∀ x y u v a b, AreaOutput Q e o f J' x u → AreaOutput Q e o f J' y v →
      Φ x y a → Φ u v b → SameRow Q a b := by
    intro x y u v a b xu yv xa ub
    obtain ⟨s,sx⟩ := kh.onto x
    obtain ⟨t',ty⟩ := kh.onto y
    obtain ⟨i,si⟩ := split.1.total s
    obtain ⟨j,tj⟩ := split.1.total t'
    obtain ⟨p,up⟩ := split.1.total u
    obtain ⟨l,vl⟩ := split.1.total v
    have ip := particle_closure_move (I':=I') (H':=H') w kc lp split.1 ks inv area ih
      si up (wu s x u sx xu)
    have jl := particle_closure_move (I':=I') (H':=H') w kc lp split.1 ks inv area ih
      tj vl (wu t' y v ty yv)
    obtain ⟨m,pm⟩ := (particle_span w kc two three (c.2.1 p) l).1
    have am := reverseRight s t' i j a m si tj ((move s t' x y sx ty a).mpr xa)
      ((move i j p l ip jl m).mpr pm)
    have bm := reverseLeft u v p l b m up vl ub pm
    exact an_unique w (an_swap w am) (an_swap w bm)
  obtain ⟨x,y,a,xa,na⟩ := live
  obtain ⟨u,xu⟩ := kj.total x
  obtain ⟨v,yv⟩ := kj.total y
  obtain ⟨p,up⟩ := kj.total u
  obtain ⟨l,vl⟩ := kj.total v
  obtain ⟨b,ub⟩ := (particle_span w kc two three (c.2.1 u) v).1
  obtain ⟨z,pz⟩ := (particle_span w kc two three (c.2.1 p) l).1
  have az := am_trans (fixed x y u v a b xu yv xa ub) (fixed u v p l b z up vl ub pz)
  have opp := particle_together_odd w kc lp two three select neg c
    (square x u p xu up) (square y v l yv vl) xa pz
  exact False.elim (na ((an_fixed w opp).mp az))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherGain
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

/-- No gain is specified. The product law on the three area maps
    forces any common gain in the two frames to be the unit. -/
theorem particle_together_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (split : SplitMotion Q K B' R') (ks : TableAction K S') (inv : ∀ u v, R' u v ↔ S' v u)
    (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (kh : TableAction K (AreaOutput Q e o f H'))
    (uv : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p)
    (c : Coupling Q e o t K Φ) (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (d : Coupling Q e o t K Ψ) (move : CouplingMove (AreaOutput Q e o f H') Ψ Φ)
    (left : CoupledTrace Q e o R' S' Φ q) (right : CoupledTrace Q e o R' S' Ψ q) :
    SameRow Q q e := by
  have area : ∀ x y u v i, R' x u → R' y v → wa Q e f o x y i → wa Q e f o u v i :=
    fun _ _ _ _ _ xu yv hit => particle_closure_area w first second fr gr ab xu yv hit
  have dual : ∀ x y u v i, S' x u → S' y v → wa Q e f o x y i → wa Q e f o u v i :=
    fun _ _ _ _ _ xu yv hit => particle_closure_area w first second fs gs (am_reverse w ab) xu yv hit
  obtain ⟨ki,vw⟩ := particle_together_rotate w kc lp two three split.1 ks inv area dual pi ih ji hj kh uv
  obtain ⟨kj,wu⟩ := particle_together_rotate w kc lp two three split.1 ks inv area dual pj ji hj ih ki vw
  have square := (particle_rotation_signs w kc two three neg pj ph pi ⟨kj,wu⟩ ⟨kh,uv⟩ ⟨ki,vw⟩).1
  exact particle_together_exclude w kc lp two three select neg split ks inv area ih kh kj wu square
    c live d move left right

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherBlock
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

/-- Intersect the two independent scalar tests with the four
    diagonal comparisons on the same pair of input tables. -/
theorem particle_together_block (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (split : SplitMotion Q K B' R') (ks : TableAction K S') (inv : ∀ u v, R' u v ↔ S' v u)
    (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (kh : TableAction K (AreaOutput Q e o f H'))
    (uv : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p)
    (once : ∀ Φ, Coupling Q e o t K Φ →
      (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o))
    (mix : ∀ u v, AreaOutput Q e o f H' e u → AreaOutput Q e o f H' f v →
      ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o) :
    ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
      CouplingMove (AreaOutput Q e o f H') Ψ Φ →
      (CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o) ∧
      ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
        (∀ q s, CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ s ↔
          SameRow Q q e ∧ SameRow Q s e ∧ ∀ x, Φ x x o) ∧
        (∀ q, (CoupledTrace Q e o R' S' Φ q ∧
          ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
            CoupledTrace Q e o R' S' Θ q) ↔ SameRow Q q e ∧ ∀ x, Φ x x o)) := by
  intro Φ Ψ c d move
  have test := particle_together_compare w kc lp two three select first second once kh mix c d move
  refine ⟨test,?_⟩
  intro active
  apply particle_together_pair w once kh c d move test
  · exact fun _ => particle_together_gain w kc lp two three select first second neg split ks inv ab
      fr gr fs gs ph pi pj ih ji hj kh uv c active d move
  exact fun _ _ => particle_together_independent w kc lp two three select first second neg split ks inv ab
    fr gr fs gs ph pi pj ih ji hj kh uv c active d move

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherWitness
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

/-- Both first-slot values survive the first simultaneous test
    on tables with exactly the same nonzero diagonal. -/
theorem particle_together_witness (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (fx : F' x e) (gx : G' x e)
    (once : ∀ Φ, Coupling Q e o t K Φ →
      (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o)) :
    let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    let probe := measure F' R' S'
    let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
    (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
      Coupling Q e o t K (OuterReading Q e o F' H') ∧ live (OuterReading Q e o F' H') ∧
      Coupling Q e o t K (OuterReading Q e o G' H') ∧ live (OuterReading Q e o G' H') ∧
      (∀ q, probe (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
      (∀ q, probe (OuterReading Q e o G' H') q ↔ SameRow Q q p)) →
    ∃ Φ Ψ, Coupling Q e o t K Φ ∧ Coupling Q e o t K Ψ ∧ live Φ ∧ live Ψ ∧
      (∀ x z, Φ x x z ↔ Ψ x x z) ∧ Φ x x e ∧ Ψ x x e ∧
      probe Φ l ∧ probe Ψ p ∧ CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e := by
  intro measure probe live outer
  have ax := particle_line_unit_product w kc two three pa.1 ff fx fx
  have bx := particle_line_unit_product w kc two three pb.1 fg fx gx
  obtain ⟨c,lc,_,_,low,_⟩ := outer B' pb ⟨x,e,bx,am_one_live w⟩
  obtain ⟨_,_,d,ld,_,high⟩ := outer A' pa ⟨x,e,ax,am_one_live w⟩
  obtain ⟨same,ce,de,_⟩ := particle_probe_collision w kc two three first second pf pg pa pb ff fg fx gx
  have basis := particle_primitive_basis w
  have fe := (first e e).mpr basis.2.1
  have fo := (first f o).mpr (ap_swap w basis.2.2.2 am_star_zero)
  have go := (second e o).mpr basis.2.2.2
  obtain ⟨u,eu⟩ := (particle_span w kc two three pb.1 e).1
  obtain ⟨v,fv⟩ := (particle_span w kc two three pb.1 f).1
  have zero := particle_section_rows w kc pb.1 eu ((am_zero w (fg e e o u fe go eu)).mpr (.inr am_refl))
  have left : OuterReading Q e o F' B' e e o := ⟨e,o,fe,zero,am_one_left⟩
  have right : OuterReading Q e o F' B' f f o := ⟨o,v,fo,fv,am_zero_left⟩
  exact ⟨_,_,c,d,lc,ld,same,ce,de,(low l).mpr am_refl,(high p).mpr am_refl,
    (once _ c).mpr ⟨left,right⟩,(once _ d).mpr ⟨(same e o).mp left,(same f o).mp right⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherRows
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

/-- A live table with blank diagonal uses both rows. Test each
    quadratic against zero constructively, then appeal to diagonal
    uniqueness in the family with the other row absent. -/
theorem particle_together_rows (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pa : PowerSpace Q e o K r A') (ax : A' x e)
    (c : Coupling Q e o t K Φ) (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) (blank : ∀ x, Φ x x o) :
    (∃ y a, Φ e y a ∧ ¬ SameRow Q a o) ∧ (∃ y b, Φ f y b ∧ ¬ SameRow Q b o) := by
  have space := particle_power_space w kc lp r
  have order : SectionOrder Q e o K r := ⟨A',pa.1,⟨x,e,ax,am_one_live w⟩,pa.2⟩
  obtain ⟨H',_,ph,zero⟩ := particle_space_blank w kc two three space pa (rc_succ (count_one w) two)
  let Ψ := CrossEvaluation Q e o F' G' H' H'
  have empty : ∀ x y, Ψ x y o := by
    intro x y
    obtain ⟨a,xa,_⟩ := ap_total w x e
    obtain ⟨b,xb,_⟩ := ap_total w x f
    have fa := (first x a).mpr xa
    have gb := (second x b).mpr xb
    have pf := (particle_primitive_label w kc two three).mpr ⟨e,first⟩
    have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
    exact ⟨a,b,fa,gb,o,o,⟨o,zero y,am_zero_right w (particle_section_aligned w kc pf.1 fa)⟩,
      ⟨o,zero y,am_zero_right w (particle_section_aligned w kc pg.1 gb)⟩,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1⟩
  have d : Coupling Q e o t K Ψ := (particle_coupling_realize w kc lp two three select first second ph ph).1
  have diag : ∀ x z, Φ x x z ↔ Ψ x x z := by
    intro x z
    exact ⟨fun hit => particle_section_rows w kc (d.2.1 x) (empty x x)
        (particle_section_single w kc two three (c.2.1 x) (blank x) hit),
      fun hit => particle_section_rows w kc (c.2.1 x) (blank x)
        (particle_section_single w kc two three (d.2.1 x) (empty x x) hit)⟩
  have only := particle_probe_diagonal w kc lp two three four select first second c d diag
  have fail (eq : ∀ x, Equivalent (Φ x) (Ψ x)) : False := by
    obtain ⟨u,v,b,hit,nz⟩ := live
    exact nz (particle_section_single w kc two three (d.2.1 u) ((eq u v b).mp hit) (empty u v))
  have check := ((select Φ).mp c).2
  constructor
  · rcases particle_space_test w kc two three four order (check e) ph zero with yes|no
    · exact yes
    exact False.elim (fail (only (.inr ⟨fun y => (no y o).mpr (zero y),empty e⟩)))
  rcases particle_space_test w kc two three four order (check f) ph zero with yes|no
  · exact yes
  exact False.elim (fail (only (.inl ⟨fun y => (no y o).mpr (zero y),empty f⟩)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherPoint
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

/-- Each nonzero first argument has a live observation. Move its
    normalized representative to the first row, with no choice of
    normalization or motion left in the conclusion. -/
theorem particle_together_point (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (rows : ∀ Φ, Coupling Q e o t K Φ → (∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
      (∀ x, Φ x x o) → (∃ y a, Φ e y a ∧ ¬ SameRow Q a o) ∧ (∃ y b, Φ f y b ∧ ¬ SameRow Q b o))
    (c : Coupling Q e o t K Φ) (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) (blank : ∀ x, Φ x x o)
    (x : X) (nx : ¬ SameRow Q x o) : ∃ y z, Φ x y z ∧ ¬ SameRow Q z o := by
  obtain ⟨u,d,uu,dx⟩ := particle_product_unit_label w nx
  obtain ⟨T',kt,_,eu⟩ := (particle_primitive_orbit w kc lp (particle_primitive_basis w).2.1 uu).mpr am_refl
  obtain ⟨Ψ,ok,move,_⟩ := particle_together_pull w kc lp select kt c
  have pass := particle_together_move (o:=o) (Q:=Q) kt move
  obtain ⟨v,a,hit,nz⟩ := (rows Ψ ok (pass.2.mpr live) (pass.1.mpr blank)).1
  obtain ⟨y,vy⟩ := kt.total v
  have ua := (move e v u y eu vy a).mp hit
  obtain ⟨l,read⟩ := (particle_primitive_label w kc two three).mp (((select Φ).mp c).1 y)
  obtain ⟨b,xb,_⟩ := ap_total w x l
  refine ⟨y,b,(read x b).mpr xb,?_⟩
  intro bo
  have uo := ap_linear w (ap_compat w xb am_refl am_refl bo) dx (am_zero_right w (ad_axis w dx))
  exact nz (ap_unique w ((read u a).mp ua) uo)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherBoth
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

/-- A nonzero graph with zero diagonal has two live components.
    The signed census contributions belong to those components. -/
theorem particle_together_both (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (rows : ∀ Φ, Coupling Q e o t K Φ → (∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
      (∀ x, Φ x x o) → (∃ y a, Φ e y a ∧ ¬ SameRow Q a o) ∧ (∃ y b, Φ f y b ∧ ¬ SameRow Q b o))
    (c : Coupling Q e o t K Φ) (blank : ∀ x, Φ x x o) :
    let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    let probe := measure F' R' S'
    let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
    (∀ Φ, Coupling Q e o t K Φ → live Φ → ∀ q, probe Φ q →
      (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o)) →
    (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
      Coupling Q e o t K (OuterReading Q e o F' H') ∧ live (OuterReading Q e o F' H') ∧
      Coupling Q e o t K (OuterReading Q e o G' H') ∧ live (OuterReading Q e o G' H') ∧
      (∀ q, probe (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
      (∀ q, probe (OuterReading Q e o G' H') q ↔ SameRow Q q p)) →
    live Φ →
    (¬ ∃ q, probe Φ q) ∧
    Coupling Q e o t K (OuterReading Q e o F' (Φ e)) ∧ live (OuterReading Q e o F' (Φ e)) ∧
    Coupling Q e o t K (OuterReading Q e o G' (Φ f)) ∧ live (OuterReading Q e o G' (Φ f)) ∧
    (∀ q, probe (OuterReading Q e o F' (Φ e)) q ↔ SameRow Q q l) ∧
    (∀ q, probe (OuterReading Q e o G' (Φ f)) q ↔ SameRow Q q p) ∧
    ∀ x y z, Φ x y z ↔ ∃ i j, OuterReading Q e o F' (Φ e) x y i ∧
      OuterReading Q e o G' (Φ f) x y j ∧ IntrinsicSum Q i j z := by
  intro measure probe live classify outer active
  obtain ⟨le,lf⟩ := rows Φ c active blank
  have pq := ((select Φ).mp c).2
  obtain ⟨co,lo,_,_,low,_⟩ := outer _ (pq e) le
  obtain ⟨_,_,cp,lp',_,high⟩ := outer _ (pq f) lf
  refine ⟨?_,co,lo,cp,lp',low,high,?_⟩
  · rintro ⟨q,hit⟩
    rcases classify Φ c active q hit with ⟨_,fo⟩|⟨_,eo⟩
    · obtain ⟨y,a,fa,nz⟩ := lf
      exact nz (particle_section_single w kc two three (c.2.1 f) fa (fo y))
    obtain ⟨y,a,ea,nz⟩ := le
    exact nz (particle_section_single w kc two three (c.2.1 e) ea (eo y))
  intro x y z
  refine (particle_coupling_expand w kc lp two three select first second c x y z).trans ?_
  constructor
  · rintro ⟨a,b,fa,gb,i,j,⟨u,eu,au⟩,⟨v,fv,bv⟩,ij⟩
    exact ⟨i,j,⟨a,u,fa,eu,au⟩,⟨b,v,gb,fv,bv⟩,ij⟩
  rintro ⟨i,j,⟨a,u,fa,eu,au⟩,⟨b,v,gb,fv,bv⟩,ij⟩
  exact ⟨a,b,fa,gb,i,j,⟨u,eu,au⟩,⟨v,fv,bv⟩,ij⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherTransport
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

/-- Even moving the reference and the motions cannot give a
    single first-input ratio to a live table with zero diagonal. -/
theorem particle_together_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (c : Coupling Q e o t K Φ) (blank : ∀ x, Φ x x o) :
    let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    let probe := measure F' R' S'
    let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
    (∀ Θ, Coupling Q e o t K Θ → (∀ x, Θ x x o) → live Θ → ¬ ∃ q, probe Θ q) →
    live Φ →
    (∀ T' U' V' W', TableAction K T' →
      (∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)) →
      (∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v)) →
      SectionMove T' W' F' → ¬ ∃ q, measure W' U' V' Φ q) := by
  intro measure probe live none active T' U' V' W' kt pass back wf
  rintro ⟨q,value⟩
  obtain ⟨Θ,ok,rev,_⟩ := particle_together_pull w kc lp select (hs_action_reverse kt) c
  have good := particle_together_move (Q:=Q) (o:=o) (hs_action_reverse kt) rev
  have step : ∀ x y u v, T' x u → T' y v → ∀ z, Φ x y z ↔ Θ u v z :=
    fun _ _ _ _ xu yv z => (rev _ _ _ _ xu yv z).symm
  exact none Θ ok (good.1.mpr blank) (good.2.mpr active)
    ⟨q,(particle_probe_transport w kc lp kt pass back wf step q).mp value⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherFamilies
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

/-- Compare the two component measurements with the possible
    weights of the whole table, including a witness off both lines. -/
theorem particle_together_families (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (neg : IntrinsicSum Q e g o)
    (hf : PowerSpace Q e o K e F' ∧ AxisWeight Q e o K L o F' ∧ F' x e)
    (hg : PowerSpace Q e o K e G' ∧ AxisWeight Q e o K L e G' ∧ G' x e)
    (pa : PowerSpace Q e o K r A') (ax : A' x e) :
    let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    let probe := measure F' R' S'
    let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
    (∀ Φ, Coupling Q e o t K Φ → live Φ → ∀ q, probe Φ q →
      (SameRow Q q l ∧ ∀ y, Φ f y o) ∨ (SameRow Q q p ∧ ∀ y, Φ e y o)) →
    (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
      Coupling Q e o t K (OuterReading Q e o F' H') ∧ live (OuterReading Q e o F' H') ∧
      Coupling Q e o t K (OuterReading Q e o G' H') ∧ live (OuterReading Q e o G' H') ∧
      (∀ q, probe (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
      (∀ q, probe (OuterReading Q e o G' H') q ↔ SameRow Q q p)) →
    (∀ Z', PowerSpace Q e o K e Z' → ∃ Φ, Coupling Q e o t K Φ ∧
      (∀ x, Φ x x o) ∧ AreaProduct Q e o f Φ Z' ∧
      ∀ Ψ, AreaProduct Q e o f Ψ Z' → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
    (∃ s, Turn Q e o s) ∧
    (∀ s, Turn Q e o s → ∃ T', TableAction K T' ∧ TableAction L T' ∧ T' e e ∧ AxisPhase Q e o T' s) ∧
    (∀ Φ, Coupling Q e o t K Φ →
      ((∀ x, Φ x x o) ↔ ∃ Z', PowerSpace Q e o K e Z' ∧ AreaProduct Q e o f Φ Z' ∧
        ∀ W', PowerSpace Q e o K e W' → AreaProduct Q e o f Φ W' → Equivalent Z' W') ∧
      ((∀ x, Φ x x o) → live Φ →
        (∀ x, ¬ SameRow Q x o → ∃ y z, Φ x y z ∧ ¬ SameRow Q z o) ∧
        (∀ T' U' V' W', TableAction K T' →
          (∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)) →
          (∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v)) →
          SectionMove T' W' F' → ¬ ∃ q, measure W' U' V' Φ q) ∧
        (∀ i, SectionOrder Q e o K i → (JointWeight Q e o K L i Φ ↔
          (SameRow Q i e ∧ JointWeight Q e o K L e Φ) ∨ (SameRow Q i r ∧ JointWeight Q e o K L r Φ))) ∧
        (∀ s T', Turn Q e o s → TableAction K T' → TableAction L T' → T' e e → AxisPhase Q e o T' s →
          ((∃ h, JointGain Q e o T' Φ h) ↔ JointWeight Q e o K L e Φ ∨ JointWeight Q e o K L r Φ)) ∧
        (¬ ∃ q, probe Φ q) ∧
        Coupling Q e o t K (OuterReading Q e o F' (Φ e)) ∧ live (OuterReading Q e o F' (Φ e)) ∧
        Coupling Q e o t K (OuterReading Q e o G' (Φ f)) ∧ live (OuterReading Q e o G' (Φ f)) ∧
        (∀ q, probe (OuterReading Q e o F' (Φ e)) q ↔ SameRow Q q l) ∧
        (∀ q, probe (OuterReading Q e o G' (Φ f)) q ↔ SameRow Q q p) ∧
        ∀ x y z, Φ x y z ↔ ∃ i j, OuterReading Q e o F' (Φ e) x y i ∧
          OuterReading Q e o G' (Φ f) x y j ∧ IntrinsicSum Q i j z)) ∧
    let line := fun i Φ Z' => Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧
      AreaProduct Q e o f Φ Z' ∧ live Φ ∧ JointWeight Q e o K L i Φ ∧
      ∀ Ψ, Coupling Q e o t K Ψ → (∀ x, Ψ x x o) → JointWeight Q e o K L i Ψ →
        ∃ d, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b) ∧
          ∀ c, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o c a b) → SameRow Q c d
    (∃ Φ Ψ, line e Φ F' ∧ line r Ψ G' ∧ ¬ JointWeight Q e o K L r Φ ∧
      ¬ JointWeight Q e o K L e Ψ) ∧
    (∃ Φ, Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧ live Φ ∧
      ∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' →
        R' e e → AxisPhase Q e o R' s → ¬ ∃ h, JointGain Q e o R' Φ h) := by
  intro measure probe live classify outer
  have rows : ∀ Φ, Coupling Q e o t K Φ → live Φ → (∀ x, Φ x x o) →
      (∃ y a, Φ e y a ∧ ¬ SameRow Q a o) ∧ (∃ y b, Φ f y b ∧ ¬ SameRow Q b o) :=
    fun _ => particle_together_rows w kc lp two three four select first second pa ax
  have none : ∀ Θ, Coupling Q e o t K Θ → (∀ x, Θ x x o) → live Θ → ¬ ∃ q, probe Θ q :=
    fun _ c blank active =>
      (particle_together_both w kc lp two three select first second rows c blank classify outer active).1
  refine ⟨fun _ => particle_alternating_lift w kc lp two three select first second neg,
    turn_exists w,fun _ => particle_line_quarter w kc lp,?_,
    particle_alternating_pair w kc lp two three four select first second neg hf hg⟩
  intro Φ c
  have decompose := particle_alternating_iff w kc lp two three select first second neg c
  refine ⟨decompose,?_⟩
  intro blank active
  obtain ⟨Z',pz,law,_⟩ := decompose.mp blank
  exact ⟨particle_together_point w kc lp two three select rows c active blank,
    particle_together_transport w kc lp select c blank none active,
    fun _ => particle_alternating_indices w kc lp two three four pz law active c,
    fun _ _ => particle_alternating_detect w kc lp two three four pz law active,
    particle_together_both w kc lp two three select first second rows c blank classify outer active⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherSelect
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

/-- Allow the scalar to vary with the frame. The same family
    is recovered even with this weaker comparison. -/
theorem particle_together_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (once : ∀ Φ, Coupling Q e o t K Φ →
      (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o))
    (kt : TableAction K T')
    (c : Coupling Q e o t K Φ)
    (pair : ∀ Ψ, Coupling Q e o t K Ψ → CouplingMove T' Ψ Φ →
      ∀ q s, CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ s ↔
        SameRow Q q e ∧ SameRow Q s e ∧ ∀ x, Φ x x o) :
    (((∃ q, CoupledTrace Q e o R' S' Φ q) ∧
      ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
        ∃ s, CoupledTrace Q e o R' S' Θ s) ↔ ∀ x, Φ x x o) := by
  constructor
  · rintro ⟨⟨q,left⟩,all⟩
    obtain ⟨Ψ,d,move,_⟩ := particle_together_pull w kc lp select kt c
    obtain ⟨s,right⟩ := all _ _ kt d move
    exact ((pair Ψ d move q s).mp ⟨left,right⟩).2.2
  intro blank
  refine ⟨⟨e,(once Φ c).mpr ⟨blank e,blank f⟩⟩,?_⟩
  intro U' Θ ku h pass
  have zero := (particle_together_move (o:=o) (Q:=Q) ku pass).1.mpr blank
  exact ⟨e,(once Θ h).mpr ⟨zero e,zero f⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherFrame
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

/-- All tests are made in the same recovered frame and for every
    exact cycle. The two scalar candidates are quantified separately. -/
theorem particle_together_frame (w : rw_marked Q e o f M D₀ P)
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
      let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
        ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
          CensusGain Q e o K R' S' C' q
      let probe := measure F' R' S'
      let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
      (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧ ¬ SameRow Q i k) ∧
      (∀ Φ, Coupling Q e o t K Φ →
        (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o)) ∧
      (∀ Φ T', Coupling Q e o t K Φ → TableAction K T' →
        ∃ Ψ, Coupling Q e o t K Ψ ∧ CouplingMove T' Ψ Φ ∧
          ∀ Θ, CouplingMove T' Θ Φ → ∀ x, Equivalent (Ψ x) (Θ x)) ∧
      (∀ T', TableAction K T' →
        (∀ u v, T' e u → T' f v → ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o) →
        ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ → CouplingMove T' Ψ Φ →
          (CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o)) ∧
      (∀ H' I' J', cycle H' I' J' → read H' I' J' →
        (∀ u v, AreaOutput Q e o f H' e u → AreaOutput Q e o f H' f v →
          ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o) ∧
        ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
          CouplingMove (AreaOutput Q e o f H') Ψ Φ →
          (CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o) ∧
          ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
            (∀ q s, CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ s ↔
              SameRow Q q e ∧ SameRow Q s e ∧ ∀ x, Φ x x o) ∧
            (∀ q, (CoupledTrace Q e o R' S' Φ q ∧
              ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
                CoupledTrace Q e o R' S' Θ q) ↔ SameRow Q q e ∧ ∀ x, Φ x x o))) ∧
      (∀ Φ, Coupling Q e o t K Φ → live Φ →
        (((∃ q, CoupledTrace Q e o R' S' Φ q) ∧
          ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
            ∃ s, CoupledTrace Q e o R' S' Θ s) ↔ ∀ x, Φ x x o)) ∧
      (∃ Φ Ψ, Coupling Q e o t K Φ ∧ Coupling Q e o t K Ψ ∧ live Φ ∧ live Ψ ∧
        (∀ x z, Φ x x z ↔ Ψ x x z) ∧ Φ x x e ∧ Ψ x x e ∧
        probe Φ l ∧ probe Ψ p ∧ CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ∧
        ∀ H' I' J', cycle H' I' J' → read H' I' J' →
          let T' := AreaOutput Q e o f H'
          (∃ Θ, Coupling Q e o t K Θ ∧ CouplingMove T' Θ Φ ∧ ¬ CoupledTrace Q e o R' S' Θ e) ∧
          (∃ Θ, Coupling Q e o t K Θ ∧ CouplingMove T' Φ Θ ∧ ¬ CoupledTrace Q e o R' S' Θ e)) ∧
      (∀ Z', PowerSpace Q e o K e Z' → ∃ Φ, Coupling Q e o t K Φ ∧
        (∀ x, Φ x x o) ∧ AreaProduct Q e o f Φ Z' ∧
        ∀ Ψ, AreaProduct Q e o f Ψ Z' → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
      (∃ s, Turn Q e o s) ∧
      (∀ s, Turn Q e o s → ∃ T', TableAction K T' ∧ TableAction L T' ∧ T' e e ∧ AxisPhase Q e o T' s) ∧
      (∀ Φ, Coupling Q e o t K Φ →
        ((∀ x, Φ x x o) ↔ ∃ Z', PowerSpace Q e o K e Z' ∧ AreaProduct Q e o f Φ Z' ∧
          ∀ W', PowerSpace Q e o K e W' → AreaProduct Q e o f Φ W' → Equivalent Z' W') ∧
        ((∀ x, Φ x x o) → live Φ →
          (∀ x, ¬ SameRow Q x o → ∃ y z, Φ x y z ∧ ¬ SameRow Q z o) ∧
          (∀ T' U' V' W', TableAction K T' →
            (∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)) →
            (∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v)) →
            SectionMove T' W' F' → ¬ ∃ q, measure W' U' V' Φ q) ∧
          (∀ i, SectionOrder Q e o K i → (JointWeight Q e o K L i Φ ↔
            (SameRow Q i e ∧ JointWeight Q e o K L e Φ) ∨ (SameRow Q i r ∧ JointWeight Q e o K L r Φ))) ∧
          (∀ s T', Turn Q e o s → TableAction K T' → TableAction L T' → T' e e → AxisPhase Q e o T' s →
            ((∃ h, JointGain Q e o T' Φ h) ↔ JointWeight Q e o K L e Φ ∨ JointWeight Q e o K L r Φ)) ∧
          (¬ ∃ q, probe Φ q) ∧
          Coupling Q e o t K (OuterReading Q e o F' (Φ e)) ∧ live (OuterReading Q e o F' (Φ e)) ∧
          Coupling Q e o t K (OuterReading Q e o G' (Φ f)) ∧ live (OuterReading Q e o G' (Φ f)) ∧
          (∀ q, probe (OuterReading Q e o F' (Φ e)) q ↔ SameRow Q q l) ∧
          (∀ q, probe (OuterReading Q e o G' (Φ f)) q ↔ SameRow Q q p) ∧
          ∀ x y z, Φ x y z ↔ ∃ i j, OuterReading Q e o F' (Φ e) x y i ∧
            OuterReading Q e o G' (Φ f) x y j ∧ IntrinsicSum Q i j z)) ∧
      let line := fun i Φ Z' => Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧
        AreaProduct Q e o f Φ Z' ∧ live Φ ∧ JointWeight Q e o K L i Φ ∧
        ∀ Ψ, Coupling Q e o t K Ψ → (∀ x, Ψ x x o) → JointWeight Q e o K L i Ψ →
          ∃ d, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b) ∧
            ∀ c, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o c a b) → SameRow Q c d
      (∃ Φ Ψ, line e Φ F' ∧ line r Ψ G' ∧ ¬ JointWeight Q e o K L r Φ ∧
        ¬ JointWeight Q e o K L e Ψ) ∧
      (∃ Φ, Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧ live Φ ∧
        ∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' →
          R' e e → AxisPhase Q e o R' s → ¬ ∃ h, JointGain Q e o R' Φ h) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,actions⟩ :=
    particle_coupling_basis w kc lp two three four neg opp ph tp tl rl gap roots
  have select := particle_coupling_select w kc two three mm prod me ne diff actions
  obtain ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,_,witness,
    cases,_,_,outer,_,general,_,_,area⟩ :=
    particle_probe_frame w kc lp two three four neg opp ph phaseGap norm tp tl rl gap roots
      td dp dl' sum aa bb mn mm nn prod me ne diff apart
  refine ⟨x,y,z,F',G',A',B',R',S',pair,first,second,hf,hg,pa,pb,ff,fg,test,dual,cl,dl,
    only,xy,xz,inv,fr,gr,fs,gs,row,left,right,back,sq,mid,allowed,law,?_⟩
  intro cycle read measure probe live
  have ax := particle_line_unit_product w kc two three pa.1 ff hf.2.2 hf.2.2
  have once : ∀ Φ, Coupling Q e o t K Φ →
      (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o) :=
    fun _ => particle_together_single w kc lp two three select first second neg opp ph
      test.1 dual.1 fr gr fs gs back
  have blocks : ∀ H' I' J', cycle H' I' J' → read H' I' J' →
        (∀ u v, AreaOutput Q e o f H' e u → AreaOutput Q e o f H' f v →
          ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o) ∧
        ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
          CouplingMove (AreaOutput Q e o f H') Ψ Φ →
          (CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o) ∧
          ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
            (∀ q s, CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ s ↔
              SameRow Q q e ∧ SameRow Q s e ∧ ∀ x, Φ x x o) ∧
            (∀ q, (CoupledTrace Q e o R' S' Φ q ∧
              ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
                CoupledTrace Q e o R' S' Θ q) ↔ SameRow Q q e ∧ ∀ x, Φ x x o)) := by
    intro H' I' J' orbit hit
    obtain ⟨U',V',W',Z',moving,nr,ns,_⟩ := area H' I' J' orbit hit
    obtain ⟨wf,we,zf,ze,_⟩ := (general _ hit.1).2 U' V' W' Z' moving
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,wf',zg',_⟩ := moving
    have mix : ∀ u v, AreaOutput Q e o f H' e u → AreaOutput Q e o f H' f v →
        ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o := by
      intro u v eu fv
      exact ⟨fun z => ns (we.mp ((wf' eu o).mpr z)),fun z => nr (ze.mp ((zg' eu o).mpr z)),
        fun z => nr (wf.mp ((wf' fv o).mpr z)),fun z => ns (zf.mp ((zg' fv o).mpr z))⟩
    obtain ⟨pu,pv,pw,ih,ji,hj⟩ := orbit
    exact ⟨mix,particle_together_block w kc lp two three select first second neg test dual.1 inv
      ph.2.2 fr gr fs gs pu pv pw ih ji hj hit.1 hit.2 once mix⟩
  refine ⟨witness,once,fun _ _ c kt => particle_together_pull w kc lp select kt c,
    fun _ kt mix _ _ => particle_together_compare w kc lp two three select first second once kt mix,
    blocks,?_,?_,?_⟩
  · intro Φ c active
    obtain ⟨H',I',J',_,_,orbit,hit,_⟩ := witness
    have pair := (blocks H' I' J' orbit hit).2
    exact particle_together_select w kc lp select once hit.1 c
      (fun Ψ d move => ((pair Φ Ψ c d move).2 active).1)
  · obtain ⟨Φ,Ψ,c,d,lc,ld,same,ce,de,low,high,ct,dt⟩ :=
      particle_together_witness w kc two three first second hf.1 hg.1 pa pb ff fg hf.2.2 hg.2.2 once outer
    refine ⟨Φ,Ψ,c,d,lc,ld,same,ce,de,low,high,ct,dt,?_⟩
    intro H' I' J' orbit hit T'
    have pair := (blocks H' I' J' orbit hit).2
    exact particle_together_separate w kc lp two three select hit.1 c ce ct
      (fun _ _ c d move => (pair _ _ c d move).1)
  exact particle_together_families w kc lp two three four select first second neg hf hg pa ax
    (fun _ c active q => ((cases _ c active).1 q).mp) outer

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- ParticleTogetherReturn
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

/-- Joint two-input comparisons at every admitted unit, before and
    after the area motion of any exact cycle. -/
theorem particle_together_return (given : (∃ x y, Q x y) ∧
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
          let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
            ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
              CensusGain Q e o K R' S' C' q
          let probe := measure F' R' S'
          let live := fun (Φ : X → X → X → Prop) => ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o
          (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧ ¬ SameRow Q i k) ∧
          (∀ Φ, Coupling Q e o t K Φ →
            (CoupledTrace Q e o R' S' Φ e ↔ Φ e e o ∧ Φ f f o)) ∧
          (∀ Φ T', Coupling Q e o t K Φ → TableAction K T' →
            ∃ Ψ, Coupling Q e o t K Ψ ∧ CouplingMove T' Ψ Φ ∧
              ∀ Θ, CouplingMove T' Θ Φ → ∀ x, Equivalent (Ψ x) (Θ x)) ∧
          (∀ T', TableAction K T' →
            (∀ u v, T' e u → T' f v → ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o) →
            ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ → CouplingMove T' Ψ Φ →
              (CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o)) ∧
          (∀ H' I' J', cycle H' I' J' → read H' I' J' →
            (∀ u v, AreaOutput Q e o f H' e u → AreaOutput Q e o f H' f v →
              ¬ F' u o ∧ ¬ G' u o ∧ ¬ F' v o ∧ ¬ G' v o) ∧
            ∀ Φ Ψ, Coupling Q e o t K Φ → Coupling Q e o t K Ψ →
              CouplingMove (AreaOutput Q e o f H') Ψ Φ →
              (CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ↔ ∀ x, Φ x x o) ∧
              ((∃ x y z, Φ x y z ∧ ¬ SameRow Q z o) →
                (∀ q s, CoupledTrace Q e o R' S' Φ q ∧ CoupledTrace Q e o R' S' Ψ s ↔
                  SameRow Q q e ∧ SameRow Q s e ∧ ∀ x, Φ x x o) ∧
                (∀ q, (CoupledTrace Q e o R' S' Φ q ∧
                  ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
                    CoupledTrace Q e o R' S' Θ q) ↔ SameRow Q q e ∧ ∀ x, Φ x x o))) ∧
          (∀ Φ, Coupling Q e o t K Φ → live Φ →
            (((∃ q, CoupledTrace Q e o R' S' Φ q) ∧
              ∀ U' Θ, TableAction K U' → Coupling Q e o t K Θ → CouplingMove U' Θ Φ →
                ∃ s, CoupledTrace Q e o R' S' Θ s) ↔ ∀ x, Φ x x o)) ∧
          (∃ Φ Ψ, Coupling Q e o t K Φ ∧ Coupling Q e o t K Ψ ∧ live Φ ∧ live Ψ ∧
            (∀ x z, Φ x x z ↔ Ψ x x z) ∧ Φ x x e ∧ Ψ x x e ∧
            probe Φ l ∧ probe Ψ p ∧ CoupledTrace Q e o R' S' Φ e ∧ CoupledTrace Q e o R' S' Ψ e ∧
            ∀ H' I' J', cycle H' I' J' → read H' I' J' →
              let T' := AreaOutput Q e o f H'
              (∃ Θ, Coupling Q e o t K Θ ∧ CouplingMove T' Θ Φ ∧ ¬ CoupledTrace Q e o R' S' Θ e) ∧
              (∃ Θ, Coupling Q e o t K Θ ∧ CouplingMove T' Φ Θ ∧ ¬ CoupledTrace Q e o R' S' Θ e)) ∧
          (∀ Z', PowerSpace Q e o K e Z' → ∃ Φ, Coupling Q e o t K Φ ∧
            (∀ x, Φ x x o) ∧ AreaProduct Q e o f Φ Z' ∧
            ∀ Ψ, AreaProduct Q e o f Ψ Z' → ∀ x, Equivalent (Φ x) (Ψ x)) ∧
          (∃ s, Turn Q e o s) ∧
          (∀ s, Turn Q e o s → ∃ T', TableAction K T' ∧ TableAction L T' ∧ T' e e ∧ AxisPhase Q e o T' s) ∧
          (∀ Φ, Coupling Q e o t K Φ →
            ((∀ x, Φ x x o) ↔ ∃ Z', PowerSpace Q e o K e Z' ∧ AreaProduct Q e o f Φ Z' ∧
              ∀ W', PowerSpace Q e o K e W' → AreaProduct Q e o f Φ W' → Equivalent Z' W') ∧
            ((∀ x, Φ x x o) → live Φ →
              (∀ x, ¬ SameRow Q x o → ∃ y z, Φ x y z ∧ ¬ SameRow Q z o) ∧
              (∀ T' U' V' W', TableAction K T' →
                (∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)) →
                (∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v)) →
                SectionMove T' W' F' → ¬ ∃ q, measure W' U' V' Φ q) ∧
              (∀ i, SectionOrder Q e o K i → (JointWeight Q e o K L i Φ ↔
                (SameRow Q i e ∧ JointWeight Q e o K L e Φ) ∨ (SameRow Q i r ∧ JointWeight Q e o K L r Φ))) ∧
              (∀ s T', Turn Q e o s → TableAction K T' → TableAction L T' → T' e e → AxisPhase Q e o T' s →
                ((∃ h, JointGain Q e o T' Φ h) ↔ JointWeight Q e o K L e Φ ∨ JointWeight Q e o K L r Φ)) ∧
              (¬ ∃ q, probe Φ q) ∧
              Coupling Q e o t K (OuterReading Q e o F' (Φ e)) ∧ live (OuterReading Q e o F' (Φ e)) ∧
              Coupling Q e o t K (OuterReading Q e o G' (Φ f)) ∧ live (OuterReading Q e o G' (Φ f)) ∧
              (∀ q, probe (OuterReading Q e o F' (Φ e)) q ↔ SameRow Q q l) ∧
              (∀ q, probe (OuterReading Q e o G' (Φ f)) q ↔ SameRow Q q p) ∧
              ∀ x y z, Φ x y z ↔ ∃ i j, OuterReading Q e o F' (Φ e) x y i ∧
                OuterReading Q e o G' (Φ f) x y j ∧ IntrinsicSum Q i j z)) ∧
          let line := fun i Φ Z' => Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧
            AreaProduct Q e o f Φ Z' ∧ live Φ ∧ JointWeight Q e o K L i Φ ∧
            ∀ Ψ, Coupling Q e o t K Ψ → (∀ x, Ψ x x o) → JointWeight Q e o K L i Ψ →
              ∃ d, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o d a b) ∧
                ∀ c, (∀ x y a b, Φ x y a → Ψ x y b → am_mul Q e o c a b) → SameRow Q c d
          (∃ Φ Ψ, line e Φ F' ∧ line r Ψ G' ∧ ¬ JointWeight Q e o K L r Φ ∧
            ¬ JointWeight Q e o K L e Ψ) ∧
          (∃ Φ, Coupling Q e o t K Φ ∧ (∀ x, Φ x x o) ∧ live Φ ∧
            ∀ s R', Turn Q e o s → TableAction K R' → TableAction L R' →
              R' e e → AxisPhase Q e o R' s → ¬ ∃ h, JointGain Q e o R' Φ h)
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
    particle_together_frame w kc lp two three four neg opp ph bz norm tp tl rl gap roots td dp dl sum aa bb mg mm nn mn me ne dist diff⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

#print axioms Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.particle_together_return
