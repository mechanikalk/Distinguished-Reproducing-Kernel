import BLongCover
import BLongError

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

/-- At r=p+1 the cleared long-spacing total and the ordinary
    double total disappear modulo p. The remainder measures the
    difference d in c+G(p)=p+d. The same l=pm is used throughout. -/
theorem blong_residue (w : rw_marked Q e o f M D P) {δ : X}
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (pr : IntrinsicSum Q p e r) (rr : am_mul Q e o r r n) (nt : am_mul Q e o n r t)
    (hm : rc_count Q e o m) (miss : ¬ CountDvd Q e o p m) (pm : am_mul Q e o p m l)
    (px : G p x) (cx : IntrinsicSum Q c x q) (hd : Whole Q e o d) (pd : IntrinsicSum Q p d q)
    (err : BLongError Q e o G p r n l t E)
    (mc : am_mul Q e o m c v) (tv : am_mul Q e o t v u) (split : IntrinsicSum Q E δ u) :
    BPEven Q e o p δ ↔ BPEven Q e o p d := by
  obtain ⟨z,y,a,C,P',X',Y,V,J,tail,scan,mean,ll,nl,cz,py',ta,xy,ve⟩ := err
  have hr := rc_succ hp.1 pr
  have hn := count_mul w hr hr rr
  have ht := count_mul w hn hr nt
  have hl := count_mul w hp.1 hm pm
  have hz := bo_signed w (bl_at_data w (blong_after w hr) data hn) tail
  have hy := bo_signed w (bo_sum_data w data) scan
  have pl := bhc_signed (show CountDvd Q e o p l from ⟨m,hm,pm⟩)
  have ex := bp_even_times w (bp_even_add w pl pl ll) hz cz
  have ey := bp_even_times w (bp_even_times w pl (.inl hn) (aq_comm w nl (cd_axis w hl))) hy py'
  have ej := bp_even_add w ex ey xy
  obtain ⟨b,av⟩ := (an_group w).reversible.toProbeSum.total a v
  obtain ⟨s,tb,_⟩ := am_total w (cd_axis w ht) b
  have js := defect_assoc w ve split (ag_distrib w av ta tv tb)
  obtain ⟨i,md,_⟩ := am_total w (cd_axis w hm) d
  obtain ⟨k,⟨g,hg,pg⟩,ki⟩ := bsg_residue w data hp hm pm px cx pd mean mc av md
  have hb := whole_add w (whole_mul w (.inl hp.1) hg pg) (whole_mul w (.inl hm) hd md) ki
  refine Iff.trans ?_ (bsg_test w data hp hm miss pm px cx hd pd mean mc av)
  constructor
  · intro yes
    exact (bp_even_product w hp (.inl ht) hb tb (bp_even_add w ej yes js)).resolve_left
      (blong_coprime w hp pr rr nt)
  intro yes
  exact bp_even_diff w (bp_even_times w yes (.inl ht)
    (aq_comm w tb (am_star_axis w (whole_real w hb)))) ej (an_swap w js)

#print axioms blong_residue
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
