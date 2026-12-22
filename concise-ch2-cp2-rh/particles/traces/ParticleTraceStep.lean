import ParticleTraceAverage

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

#print axioms particle_trace_commute
#print axioms particle_trace_step
#print axioms particle_trace_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
