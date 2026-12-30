import BCeReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {X₁ Y₁ L₁ : X}

/-- Keep the same multiplier a at each spacing. Given the bound by
    a d² at d, the discrepancy there costs at most a l n². -/
theorem bhs_term (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hn : rc_count Q e o n)
    (vol : BCnC Q e o n t) (tt : IntrinsicSum Q t t v)
    (nn : am_mul Q e o n n s) (ls : am_mul Q e o l s r)
    (two : IntrinsicSum Q e e i) (four : am_mul Q e o i i p)
    (hk : rc_count Q e o k) (pk : am_mul Q e o p k m)
    (kl : am_mul Q e o k l X₁) (kv : am_mul Q e o k v Y₁)
    (ha : rc_count Q e o a) (ar : am_mul Q e o a r z₁)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dj : SameRow Q d j)
    (term : BCnTerms Q e o G n d x) (part : BCnPart Q e o G l j y)
    (Xx : am_mul Q e o X₁ x u) (Yy : am_mul Q e o Y₁ y h)
    (bound : ∀ g, BOTotal Q e o G d g → BEBox Q e o m a d g) :
    BCnGap Q e o u h z₁ := by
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
  have qg := am_move w qG am_refl (am_rev (obs.2.2 d j g G' hd nd dj read alt)) am_refl
  obtain ⟨W,Dz,_⟩ := am_total w (cd_axis w hD) z
  obtain ⟨J,_,cs⟩ := cd_mul w hc (count_mul w hn hn nn)
  obtain ⟨K,JJ⟩ := plus J J
  obtain ⟨H,KK⟩ := plus K K
  have estimate := bcn_kernel w hd nd db bc hn kernel vol dc bU Dz tt nn cs JJ KK
  obtain ⟨g₁,d₁,y₁,mg,dd,ad₁,small⟩ := bound g read
  obtain ⟨f,hf,bd⟩ := cd_mul w hb hd
  obtain ⟨Q₁,hQ,qf⟩ := cd_mul w hq hf
  have fc := am_compose w bd dc bU
  have Qc := am_compose w qf fc (aq_comm w Dq (cd_axis w hq))
  have QJ := bhc_assoc w Qc cs ls
  obtain ⟨A,hA,af⟩ := cd_mul w ha hf
  obtain ⟨L,_,aQ⟩ := cd_mul w ha hQ
  have df := be_mono w hd ⟨e,count_one w,db⟩ dd (aq_comm w bd (cd_axis w hd))
  have yd := be_mono w ha df ad₁ af
  exact bcn_clear w hp np hk hq (obs.2.1 d g hd nd read) hD hA Dq qg gz Dz kl kv
    Xx Yy pk mg (bcn_four w two four JJ KK) (count_mul w hc (count_mul w hn hn nn) cs)
    estimate (be_extent w yd small) (packet_commute w af qf aQ) (am_compose w aQ QJ ar)

/-- The comparison uses one bound for the whole prefix through n.
    Its multiplier may depend on the chosen upper endpoint. -/
theorem bhs_mix (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (nz : ¬ SameRow Q n o)
    (hl : rc_count Q e o l) (ha : rc_count Q e o a₁)
    (nn : am_mul Q e o n n s) (ns : am_mul Q e o n s t)
    (al : am_mul Q e o a₁ l L₁) (Lt : am_mul Q e o L₁ t j)
    (jj : IntrinsicSum Q j j z) (vol : BCnC Q e o n a) (aa : IntrinsicSum Q a a b)
    (read : BOScan Q e o (BOTotal Q e o (BODiv Q e o G)) o n u)
    (mass : BOScan Q e o (BCnPart Q e o G l) o n v)
    (hk : rc_count Q e o k) (kl : am_mul Q e o k l i) (kb : am_mul Q e o k b r)
    (iu : am_mul Q e o i u x) (rv : am_mul Q e o r v y)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d p) (pk : am_mul Q e o p k m)
    (bound : ∀ D g, rc_count Q e o D → ¬ SameRow Q D o → Within Q e o D n →
      BOTotal Q e o G D g → BEBox Q e o m a₁ D g) :
    BCnGap Q e o x y z := by
  have hv := (bcn_cube w hn vol nn ns).1
  have hb := count_add w hv hv aa
  have hs := count_mul w hn hn nn
  obtain ⟨R,_,ls⟩ := cd_mul w hl hs
  obtain ⟨S,hS,Ls⟩ := cd_mul w (count_mul w ha hl al) hs
  have aR := bhc_assoc w al ls Ls
  refine bcn_collect w (count_mul w hk hl kl) (count_mul w hk hb kb)
    (count_one w) (count_one w) am_one_left (be_pos w hn nz) hn hS
    am_one_left (packet_commute w Ls ns Lt) jj ?_ (bcn_abel w data hn read) mass iu rv
  intro D I X Y U V hD nD DI Dn term part iX rY
  have gap := bhs_term w data hn vol aa nn ls two four hk pk kl kb ha aR
    hD nD DI term part iX rY (fun g => bound D g hD nD Dn)
  exact ⟨fun _ => gap,fun _ => gap⟩

#print axioms bhs_term
#print axioms bhs_mix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
