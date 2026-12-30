import BCnKernel
import BCnTransfer
import BCnMass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

theorem bcn_four (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e i) (four : am_mul Q e o i i p)
    (xx : IntrinsicSum Q x x y) (yy : IntrinsicSum Q y y z) :
    am_mul Q e o p x z :=
  am_compose w four ((ri_double w two).mpr xx) ((ri_double w two).mpr yy)

variable {X₁ Y₁ : X}

/-- The cost on a late term is l·n². An early term costs a fixed
    multiple of this, independent of the clearing choice. -/
theorem bcn_term (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hn : rc_count Q e o n)
    (vol : BCnC Q e o n t) (tt : IntrinsicSum Q t t v)
    (nn : am_mul Q e o n n s) (ls : am_mul Q e o l s r)
    (two : IntrinsicSum Q e e i) (four : am_mul Q e o i i p)
    (hk : rc_count Q e o k) (pk : am_mul Q e o p k m)
    (kl : am_mul Q e o k l X₁) (kv : am_mul Q e o k v Y₁)
    (ha : rc_count Q e o a) (ar : am_mul Q e o a r Z)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dj : SameRow Q d j)
    (term : BCnTerms Q e o G n d x) (part : BCnPart Q e o G l j y)
    (Xx : am_mul Q e o X₁ x u) (Yy : am_mul Q e o Y₁ y h) :
    ( (∀ g z, BOTotal Q e o G d g → am_mul Q e o m g z → Box Q e o z a) →
        BCnGap Q e o u h Z) ∧
    ( (∀ g z f, BOTotal Q e o G d g → am_mul Q e o m g z →
        am_mul Q e o d d f → Box Q e o z f) → BCnGap Q e o u h r) := by
  obtain ⟨b,c,g,z,db,bc,read,kernel,gz⟩ := term
  obtain ⟨B,C,U,D,q,G',jB,BC,jC,BU,hq,Dq,alt,qG⟩ := part
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have bB := grp.single ((ag_rows w dj am_refl am_refl).mp db) jB
  have cC := grp.single ((ag_rows w bB am_refl am_refl).mp bc) BC
  have dc := am_move w jC (am_rev dj) (am_rev cC) am_refl
  have bU := am_move w BU (am_rev bB) am_refl am_refl
  have hb := rc_succ hd db
  have hc := rc_succ hb bc
  have hi := rc_succ (count_one w) two
  have ni := ri_two_live w two
  have hp := count_mul w hi hi four
  have np := aq_live w four ni ni
  have hD := count_mul w hb (count_mul w hd hc dc) bU
  have obs := bo_sum_data w (bo_sum_data w data)
  have qg := am_move w qG (am_refl) (am_rev (obs.2.2 d j g G' hd nd dj read alt)) am_refl
  obtain ⟨W,Dz,_⟩ := am_total w (cd_axis w hD) z
  obtain ⟨J,_,cs⟩ := cd_mul w hc (count_mul w hn hn nn)
  obtain ⟨K,JJ⟩ := plus J J
  obtain ⟨H,KK⟩ := plus K K
  have estimate := bcn_kernel w hd nd db bc hn kernel vol dc bU Dz tt nn cs JJ KK
  obtain ⟨g₁,mg,_⟩ := am_total w (cd_axis w (count_mul w hp hk pk)) g
  obtain ⟨f,hf,bd⟩ := cd_mul w hb hd
  obtain ⟨Q₁,hQ,qf⟩ := cd_mul w hq hf
  have fc := am_compose w bd dc bU
  have Qc := am_compose w qf fc (aq_comm w Dq (cd_axis w hq))
  have QJ := bhc_assoc w Qc cs ls
  constructor
  · intro early
    obtain ⟨A,hA,af⟩ := cd_mul w ha hf
    obtain ⟨L,_,aQ⟩ := cd_mul w ha hQ
    have aA := be_mono w ha (be_pos w hf (aq_live w bd (roc_live w hd db) nd))
      (am_one_right w (cd_axis w ha)) af
    exact bcn_clear w hp np hk hq (obs.2.1 d g hd nd read) hD hA Dq qg gz Dz kl kv
      Xx Yy pk mg (bcn_four w two four JJ KK) (count_mul w hc (count_mul w hn hn nn) cs)
      estimate (be_extent w aA (early g g₁ read mg)) (packet_commute w af qf aQ)
      (am_compose w aQ QJ ar)
  intro late
  obtain ⟨d₁,_,dd⟩ := cd_mul w hd hd
  have df := be_mono w hd ⟨e,count_one w,db⟩ dd (aq_comm w bd (cd_axis w hd))
  exact bcn_clear w hp np hk hq (obs.2.1 d g hd nd read) hD hf Dq qg gz Dz kl kv
    Xx Yy pk mg (bcn_four w two four JJ KK) (count_mul w hc (count_mul w hn hn nn) cs)
    estimate (be_extent w df (late g g₁ d₁ read mg dd)) qf QJ

#print axioms bcn_four
#print axioms bcn_term
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
