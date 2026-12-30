import BYbForce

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

/-- A lower quadratic estimate through the preceding cut doubles
    at n when its signed reading dominates its absolute total with
    the prescribed multiplier. -/
def BYbDouble (Q : X → X → Prop) (e o : X) (F : X → X → Prop)
    (d z β : X) (R₀ : Prop) : Prop :=
  ∀ J b s n v k x u r y g, rc_count Q e o J → ¬ SameRow Q J o → Within Q e o β J →
    IntrinsicSum Q J e b → am_mul Q e o d b s → rc_count Q e o n → Within Q e o s n →
    IntrinsicSum Q n e v → rc_count Q e o k → BOTotal Q e o F n x →
    am_mul Q e o v v u → am_mul Q e o k u r → am_mul Q e o z x y →
    IntrinsicSum Q r r g → BYbRate Q e o F e z k b n R₀ → Within Q e o g y ∨ R₀

theorem byb_double (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (clean : BSpAvoid Q e o h t)
    (zero : ∀ p, CountPrime Q e o p → CountDvd Q e o p t →
      ∀ x, BUCoeff Q e o A B h p x → SameRow Q x o)
    (scan : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t j)
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (pm : am_mul Q e o p m l) (ql : am_mul Q e o q l a)
    (aa : am_mul Q e o a a c) (cj : am_mul Q e o c j i) (it : Within Q e o i t)
    (tt : am_mul Q e o t t d) (hz : Aligned Q e z) (cap : Box Q e o z m)
    (hC : rc_count Q e o γ) (Cz : am_mul Q e o γ z δ)
    (dom : ∀ n x f y, rc_count Q e o n → Within Q e o β n →
      BOTotal Q e o (BUCoeff Q e o A B h) n x →
      BOTotal Q e o (BSmSize Q e o (BUCoeff Q e o A B h)) n f →
      am_mul Q e o z x y → Smaller Q e o f y ∨ R₀) :
    BYbDouble Q e o (BUCoeff Q e o A B h) d δ β R₀ := by
  intro J b s n v k x u r y g hJ nJ bj Jb db hn sn nv hk read vv ku δx rr rate
  have hd := count_mul w ht ht tt
  have nd := aq_live w tt nt nt
  have hδ := am_closed w Cz hz
  have data := (bu_reading w hA hB mask).1
  obtain ⟨f₀,total⟩ := bo_exists w (bo_sum_data w (bmag_size_data w data)) (rc_null am_refl) hn
  obtain ⟨η,zx,_⟩ := am_total w hz x
  have hb := rc_succ hJ Jb
  have bn := within_trans w (be_mono w hb (be_pos w hd nd) (am_one_right w (cd_axis w hb))
    (aq_comm w db (cd_axis w hb))) sn
  rcases dom n x f₀ η hn (within_trans w bj (within_trans w ⟨e,count_one w,Jb⟩ bn))
    read total zx with ⟨ω,hω,_,fω⟩|done
  case inr => exact .inr done
  obtain ⟨G₀,hG,nG,ratio,all⟩ := byb_period w hA hB mask hJ nJ Jb hk hδ rate ht nt j clean zero scan
  have hp := rc_succ (count_one w) two
  have hl := count_mul w hp hm pm
  have ha := count_mul w (count_mul w hp hp four) hl ql
  obtain ⟨hj,nj⟩ := bge_scan w ht nt scan
  obtain ⟨ξ,_,at'⟩ := cd_mul w ha ht
  have bound := byb_ratio_bound w ht nt hj nj hG nG ratio ha aa cj it at'
  obtain ⟨ρ,hρ,Cm⟩ := cd_mul w hC hm
  obtain ⟨σ,_,lr⟩ := cd_mul w hl (count_mul w hk (count_mul w (rc_succ hn nv) (rc_succ hn nv) vv) ku)
  obtain ⟨τ,_,ρf⟩ := cd_mul w hρ (byb_sign_count w total)
  obtain ⟨μ,tδ,_⟩ := am_total w (cd_axis w ht) δ
  obtain ⟨ν,_,Gk⟩ := cd_mul w hG hk
  have box := bq_box_mul w (be_self w hC) cap Cz Cm
  rcases byb_force w data ht nt hd nd hJ nJ Jb db hn sn nv hδ box hρ hk hl two four ql
    at' bound tδ Gk (all d μ ν tt tδ Gk) total vv ku lr ρf with le|done
  case inr => exact .inr done
  obtain ⟨χ,hχ,Cf⟩ := cd_mul w hC (byb_sign_count w total)
  have mg := bhc_assoc w (aq_comm w pm (cd_axis w hm)) ((ri_double w two).mpr rr) lr
  have mχ := bhc_assoc w (aq_comm w Cm (cd_axis w hm)) Cf ρf
  have hr := count_mul w hk (count_mul w (rc_succ hn nv) (rc_succ hn nv) vv) ku
  exact .inl (within_trans w (be_order w hm nm (count_add w hr hr rr) hχ mg mχ le)
    (be_mono w hC ⟨ω,hω,fω⟩ Cf (bhc_assoc w Cz zx δx)))

#print axioms BYbDouble
#print axioms byb_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
