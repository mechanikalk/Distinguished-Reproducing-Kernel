import BLjBasic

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- On the other side of the prime comparison, the preceding pair
    propagates the stronger bound without looking ahead. -/
theorem blj_large (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p v) (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (tt : am_mul Q e o t t d) (dp : Within Q e o d p)
    (tv : am_mul Q e o t v u) (gap : ∃ a, IntrinsicSum Q p p a ∧ Within Q e o a u)
    (pos : BLjClear Q e o G p α) : BLjGrow Q e o G p t α := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hi,data⟩ := bo_layer w src path
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have one := bk_unit w unit path
  obtain ⟨q,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨l,hl,rr⟩ := cd_mul w hr.1 hr.1
  intro k a x pow ka ax
  refine ⟨pos k a x pow ka ax,?_⟩
  refine rpow_induct pow (fun k a => ∀ x, Within Q e o k α → G a x →
    ∀ j m y b, IntrinsicSum Q k e j → Within Q e o j α →
      am_mul Q e o p a m → G m y → am_mul Q e o t x b → Within Q e o b y)
    ?_ ?_ x ka ax
  · intro k a ko ae x _ ax j m y b kj ja pm my tx
    have pa := (rpow_zero_iff w (cd_axis w hp.1) ko).mpr ae
    have hy := pos _ _ _ (rpow_succ pa kj pm) ja my
    have ex := data.2.2 e a e x (count_one w) (am_one_live w) (am_rev ae) one ax
    have mp := am_congr w pm (am_one_right w (cd_axis w hp.1)) am_refl ae
    have bt := am_congr w tx (am_one_right w (cd_axis w ht)) am_refl (am_rev ex)
    obtain ⟨z,pz⟩ := data.1 p hp.1 hp.2.1
    have zy := data.2.2 p m z y hp.1 hp.2.1 (am_rev mp) pz my
    have vi := (ag_rows w am_refl am_refl zy).mp (bo_prime w src unit path hp fp pz)
    obtain ⟨c,pc,cu⟩ := gap
    obtain ⟨g,_,ty⟩ := cd_mul w ht hy
    have du := within_trans w dp (within_trans w ⟨p,hp.1,pc⟩ cu)
    exact be_order w ht nt (count_move w ht (am_rev bt)) hy
      (am_move w tt am_refl (am_rev bt) am_refl) ty
      (within_trans w du (be_mono w ht ⟨i,hi,vi⟩ tv ty))
  intro k j a m pa ih kj pm y ja my n c z g jn na mc cz ty
  obtain ⟨x,ax⟩ := data.1 a (bmo_count w hp.1 pa) (bmo_live w hp.2.1 pa)
  have ka := within_trans w ⟨e,count_one w,kj⟩ ja
  have hx := pos k a x pa ka ax
  have hy := pos j m y (rpow_succ pa kj pm) ja my
  obtain ⟨b,_,tx⟩ := cd_mul w ht hx
  have by' := ih x ka ax j m y b kj ja pm my tx
  have hz := pos n c z (rpow_succ (rpow_succ pa kj pm) jn mc) na cz
  obtain ⟨a',ra,ha⟩ := bmo_pow w hr.1 (rpow_count pa)
  have na := bmo_live w hr.2.1 ra
  obtain ⟨m',hm,rm⟩ := cd_mul w hr.1 ha
  obtain ⟨c',hc,lc⟩ := cd_mul w hl ha
  obtain ⟨y',my'⟩ := data.1 m' hm (aq_live w rm hr.2.1 na)
  obtain ⟨s,cs⟩ := data.1 c' hc (aq_live w lc (aq_live w rr hr.2.1 hr.2.1) na)
  have hs := (bpy_column w hA hB mask hr cut path (rpow_succ ra kj rm)
    (bhc_assoc w rr rm lc) my' cs).2.1
  have eq := bpy_full w hA hB mask hp keep fp hr cut pp rr path pa ra
    (am_compose w pp pm mc) lc pm ax my cz cs
  exact bpy_large_next w hp.1 ht nt tt dp tv gap hy hz hs eq tx by' ty

#print axioms blj_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
