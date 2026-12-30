import BYwAverage1
import BYwTranspose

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The total charge on all n sources is at most a quarter of ln.
    Here s n = r² and r = d². The two size comparisons concern the
    fixed block cutoff J and the endpoint d. -/
theorem byw_average (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hn : rc_count Q e o n) (hr : rc_count Q e o r) (hd : rc_count Q e o d)
    (sn : am_mul Q e o s n u) (rr : am_mul Q e o r r u) (dd : am_mul Q e o d d r)
    (ke : IntrinsicSum Q k e α) (two : IntrinsicSum Q e e q) (three : IntrinsicSum Q q e t)
    (four : am_mul Q e o q q m) (eight : am_mul Q e o q m g)
    (twenty : am_mul Q e o g t h) (forty : am_mul Q e o h q p)
    (bound : ∃ y, am_mul Q e o h α y ∧ Within Q e o y J)
    (Jpos : ¬ SameRow Q J o) (kd : Within Q e o k d)
    (ds : ∃ y, am_mul Q e o p s y ∧ Within Q e o y d) (Jr : Within Q e o J r)
    (read : BOScan Q e o (BYwLine Q e o J k l u s) o n z)
    (lN : am_mul Q e o l n x) (mz : am_mul Q e o m z v) : Within Q e o v x := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hq := rc_succ (count_one w) two
  have ht := rc_succ hq three
  have hm := count_mul w hq hq four
  have hg := count_mul w hq hm eight
  have hh := count_mul w hg ht twenty
  have hx := count_mul w hl hn lN
  obtain ⟨β,hβ,al⟩ := cd_mul w (rc_succ hk ke) hl
  obtain ⟨a,ha,bn⟩ := cd_mul w hβ hn
  obtain ⟨γ,add⟩ := plus k d
  have hγ := count_add w hk hd add
  obtain ⟨b,hb,gl⟩ := cd_mul w hγ hl
  obtain ⟨G,data,pos,rule,scan⟩ := byw_transpose w hJ hk hl hs ns hn hr hd sn rr dd ke al bn add gl read
  have hu := count_mul w hr hr rr
  have hz := (bsz_flat_mono w data pos hu hu (bo_inside w) scan scan).1
  obtain ⟨A,hA,ta⟩ := cd_mul w ht ha
  obtain ⟨B,hB,tb⟩ := cd_mul w ht hb
  obtain ⟨c,hc,JB⟩ := cd_mul w hJ hB
  obtain ⟨D',_,rc⟩ := cd_mul w hr hc
  obtain ⟨U',ad⟩ := plus A D'
  obtain ⟨Z',_,Jz⟩ := cd_mul w hJ hz
  have budget := byw_budget w data pos ha hb hJ hr Jr rr two three ta tb JB rc ad rule scan Jz
  obtain ⟨X',_,Jx⟩ := cd_mul w hJ hx
  obtain ⟨y,hy,yJ⟩ := bound
  obtain ⟨i,_,gA⟩ := cd_mul w hg hA
  have yx := am_compose w hy (bhc_assoc w al lN bn) (am_compose w twenty ta gA)
  have iX := be_mono w hx yJ (aq_comm w yx (cd_axis w hx)) (aq_comm w Jx (cd_axis w hx))
  obtain ⟨η,hη,hY⟩ := cd_mul w hh hγ
  obtain ⟨θ,_,rη⟩ := cd_mul w hr hη
  have θn := byw_average_length w hh hs ns hn hr hd sn rr dd two forty kd ds add hY hη rη
  obtain ⟨μ,hμ,hb'⟩ := cd_mul w hh hb
  obtain ⟨ν,_,rμ⟩ := cd_mul w hr hμ
  have θl := am_compose w rη (am_compose w hY gl hb') rμ
  have νx := be_mono w hl θn (aq_comm w θl (cd_axis w hl)) lN
  obtain ⟨ρ,hρ,Jμ⟩ := cd_mul w hJ hμ
  obtain ⟨j,_,rρ⟩ := cd_mul w hr hρ
  have gc := packet_commute w JB (bhc_assoc w twenty tb hb') Jμ
  have gD := packet_commute w rc gc rρ
  have jX := be_mono w hJ νx (packet_commute w rμ Jμ rρ) Jx
  exact byw_average_end w hJ Jpos hg hx (count_mul w hm hz mz) two eight Jz mz Jx ad budget gA iX gD jX

#print axioms byw_average
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
