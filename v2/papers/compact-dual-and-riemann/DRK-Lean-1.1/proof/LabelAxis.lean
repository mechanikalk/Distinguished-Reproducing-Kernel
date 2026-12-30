import LabelRoots
import LabelAvoid

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R M D P M' D' P' : X → X → Prop}
variable {K L K' L' : X → X → X → Prop} {e o f i p g : X}

/-- Recover a line from the incidence pattern of a single output. -/
def LabelLine (B : X → X → Prop) (b x : X) : Prop :=
  ∃ t, (∃ z, B t z) ∧ ∀ z, B t z → ¬ (B b z ∨ B x z)

/-- For nonzero a = h(x,b), the multiplier t satisfies conjugate(t) * a = v
for an allowed pairing v. -/
def LabelAxisLaw (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  ∀ (H : X → Prop) k,
    let T := thermal_rebuild_trace (PairedOutputs Q e o K L) H
    TraceOnlyPair T k →
    let B := fun x y => T x y k
    let W := LabelCoefficients Q e o k
    ∀ b, ¬ SameRow Q b o →
      (∀ x, LabelLine B b x ↔ ∃ t, am_mul Q e o t b x) ∧
      ∀ x a, ap_value Q e o x b a →
        ((∃ y, LabelLine B b y ∧ B x y) ↔ ¬ SameRow Q a o) ∧
        (∀ y, (LabelLine B b y ∧ B x y) ↔
          ∃ t u v, am_mul Q e o t b y ∧ am_star Q e o t u ∧ am_mul Q e o u a v ∧ W v) ∧
        (¬ SameRow Q a o → ∀ v, W v →
          ∃ t u y, am_mul Q e o t b y ∧ am_star Q e o t u ∧ am_mul Q e o u a v ∧
            LabelLine B b y ∧ B x y)

theorem label_axis_law (w : rw_marked Q e o f M D P)
    (law : LabelFibreLaw Q e o K L) : LabelAxisLaw Q e o K L := by
  intro H k T only B W b nb
  obtain ⟨⟨a,wa⟩,nz,eq,_,_,forward⟩ := law H k only
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆,r₁,r₂,r₃,r₄,r₅,r₆,cover⟩ := label_roots w wa
  have line : ∀ x, LabelLine B b x ↔ ∃ t, am_mul Q e o t b x := by
    intro x
    refine ⟨forward b x nb,?_⟩
    rintro ⟨d,db⟩
    obtain ⟨r,rr,nr,no,no'⟩ := label_avoid w (ad_axis w db) r₁ r₂ r₃ r₄ r₅ r₆ cover nz
    obtain ⟨t,rt,_⟩ := am_total w rr b
    have nt : ¬ Origin Q t := fun ot => ((am_zero w rt).mp ((am_is_zero w).mp ot)).elim nr nb
    obtain ⟨c,rc,_,ca,_⟩ := am_star_total w wa.1
    obtain ⟨z,zt⟩ := rpb_fibre w nt rc
    have tz := ap_swap w zt ca
    refine ⟨t,⟨z,(eq _ _ _ tz).mpr wa⟩,?_⟩
    intro y ty
    obtain ⟨h,bh,_⟩ := ap_total w b y
    obtain ⟨j,rh,_⟩ := am_total w rr h
    have wj := (eq _ _ _ (ap_linear w bh rt rh)).mp ty
    rintro (byHit|xy)
    · exact no ⟨h,j,(eq _ _ _ bh).mp byHit,wj,rh⟩
    obtain ⟨l,dh,_⟩ := am_total w (ad_axis w db) h
    have wl := (eq _ _ _ (ap_linear w bh db dh)).mp xy
    obtain ⟨i,dj,_⟩ := am_total w (ad_axis w db) j
    obtain ⟨m,rl,_⟩ := am_total w rr l
    obtain ⟨s,dr,_⟩ := am_total w (ad_axis w db) r
    obtain ⟨n,sh,_⟩ := am_total w (am_closed w dr rr) h
    have im := am_trans (am_rev (am_assoc w dr rh sh dj))
      (am_assoc w (aq_comm w dr rr) dh sh rl)
    exact no' ⟨l,j,m,wl,wj,rl,am_move w dj am_refl am_refl im⟩
  refine ⟨line,?_⟩
  intro x h xb
  have fibre : ∀ y, (LabelLine B b y ∧ B x y) ↔
      ∃ t u v, am_mul Q e o t b y ∧ am_star Q e o t u ∧ am_mul Q e o u h v ∧ W v := by
    intro y
    constructor
    · rintro ⟨ly,xy⟩
      obtain ⟨t,tb⟩ := (line y).mp ly
      obtain ⟨u,ru,tu,_⟩ := am_star_total w (ad_axis w tb)
      obtain ⟨v,uh,_⟩ := am_total w ru h
      exact ⟨t,u,v,tb,tu,uh,(eq _ _ _ (ah_right w xb tu tb (aq_comm w uh xb.1))).mp xy⟩
    rintro ⟨t,u,v,tb,tu,uh,wv⟩
    exact ⟨(line y).mpr ⟨t,tb⟩,(eq _ _ _ (ah_right w xb tu tb (aq_comm w uh xb.1))).mpr wv⟩
  have all : ¬ SameRow Q h o → ∀ v, W v →
      ∃ t u y, am_mul Q e o t b y ∧ am_star Q e o t u ∧ am_mul Q e o u h v ∧
        LabelLine B b y ∧ B x y := by
    intro nh v wv
    obtain ⟨u,uh⟩ := ap_divide w xb.1 wv.1 nh
    obtain ⟨t,rt,_,tu,_⟩ := am_star_total w (ad_axis w uh)
    obtain ⟨y,tb,_⟩ := am_total w rt b
    exact ⟨t,u,y,tb,tu,uh,(fibre y).mpr ⟨t,u,v,tb,tu,uh,wv⟩⟩
  refine ⟨?_,fibre,all⟩
  constructor
  · rintro ⟨y,hits⟩ ho
    obtain ⟨_,_,v,_,_,uh,wv⟩ := (fibre y).mp hits
    exact nz v wv ((am_zero w uh).mpr (.inr ho))
  intro nh
  obtain ⟨_,_,y,_,_,_,hits⟩ := all nh a wa
  exact ⟨y,hits⟩

#print axioms label_axis_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
