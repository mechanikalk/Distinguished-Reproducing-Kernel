import BIvRate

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

/-- Once the estimate covers a full prefix, every preceding pass
    uses exactly one further power of the same harmonic sum. -/
theorem biv_more (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (prev : BIvRate Q e o (BODiv Q e o F) i) : BIvAll Q e o F j := by
  intro m hm nm
  obtain ⟨b,hb,all⟩ := prev m hm nm
  refine ⟨b,hb,?_⟩
  intro N l h u v k hN bN full lu hv um n y hn nn lim t' d' ht' nt' hd' nd' hit
  have hl := full.1
  have hh := full.2.2.1
  obtain ⟨a,la,ha⟩ := bmo_pow w hl hi
  obtain ⟨r,hr',hr⟩ := bmo_pow w hh hi
  obtain ⟨t,ht,at'⟩ := cd_mul w ha hm
  have lt := bhc_assoc w ((rpow_step w la ij).mp lu) at' um
  have h_r := (rpow_step w hr' ij).mp hv
  obtain ⟨q,⟨_,_,hq,H,aux,rule,scan⟩,qh⟩ := biv_prefix w hn hN lim full
  obtain ⟨p,hp,qr⟩ := cd_mul w hq hr
  have pv := be_mono w hr qh (aq_comm w qr (cd_axis w hr)) (aq_comm w h_r (cd_axis w hr))
  refine be_more w hn pv (biv_budget w data aux hn nn hl ht hr (rc_null am_refl) rule scan
    ?_ lt qr (am_zero_right w (cd_axis w hl)) ((rc_add_zero w am_refl).mpr am_refl) ht' nt' hd' nd' hit)
  intro d x hd nd dn read
  exact .inl (all N l h a r t hN bN full la hr' at' d x hd nd (within_trans w dn lim) read)

/-- No point or earlier growth test is supplied. -/
theorem biv_earlier (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o) (fade : BOFades Q e o F j) :
    BIvAll Q e o F j := by
  refine rc_induct hj (fun k => ∀ G, BOData Q e o G → ¬ SameRow Q k o →
    BOFades Q e o G k → BIvAll Q e o G k) ?_ ?_ F data nj fade
  · exact fun _ ko _ _ nk _ => (nk ko).elim
  intro i k hi ih ik G src _ next
  have start := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have pass := (bsp_split w src (bo_more (bo_begin am_refl) start) hi (an_swap w ik)).mp next
  have out := bo_repeat_data w src
  rcases hs_row_cases w i o with io|ni
  · obtain ⟨H,path,thin⟩ := pass
    exact biv_first w src ((bcr_zero w out).mp ⟨H,bsp_index w path io,thin⟩)
      (am_rev ((rc_add_zero w io).mp (an_swap w ik)))
  exact biv_more w src hi ik (biv_original w out (ih _ out ni pass))

#print axioms biv_more
#print axioms biv_earlier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
