import BDsReturn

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

/-- Split off all the prime directions in d. At each step the whole
    block belongs to d, so the same block can be removed from d*m. -/
theorem bsl_product (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (clean : BSpAvoid Q e o d m) (dm : am_mul Q e o d m n)
    (dx : G d x) (my : G m y) (nz : G n z) : am_mul Q e o x y z := by
  refine row_count_descent w (fun d => ∀ n x z, ¬ SameRow Q d o →
    BSpAvoid Q e o d m → am_mul Q e o d m n → G d x → G n z → am_mul Q e o x y z)
    ?_ hd n x z nd clean dm dx nz
  intro d hd ih n x z nd clean dm dx nz
  rcases hs_row_cases w d e with de|ne
  · exact bsp_factor_unit w data one hm nm de dm dx my nz
  obtain ⟨p,hp,pd⟩ := count_prime_factor w hd nd ne
  obtain ⟨k,b,c,block⟩ := bx_block_exists w hd nd hp pd
  obtain ⟨hb,nb,_,_,_,_,_,lt⟩ := bx_block_info w block
  obtain ⟨_,_,pow,hc,pc,bc⟩ := block
  have nc := fun co => pc (cd_zero w hp.1 co)
  obtain ⟨l,hl,cm⟩ := cd_mul w hc hm
  have pl : ¬ CountDvd Q e o p l :=
    fun hit => clean p hp ((count_euclid w hp hc hm cm hit).resolve_left pc) pd
  obtain ⟨u,bu⟩ := data.1 b hb nb
  obtain ⟨v,cv⟩ := data.1 c hc nc
  obtain ⟨r,lr⟩ := data.1 l hl (aq_live w cm nc nm)
  have sub : CountDvd Q e o c d := ⟨b,hb,aq_comm w bc (cd_axis w hc)⟩
  have vr := ih c hc lt l v r nc (fun q hq qm qc =>
    clean q hq qm (cd_trans w qc sub)) cm cv lr
  have uv := fac p k b c d u v x hp pow hc pc bc bu cv dx
  have ur := fac p k b l n u r z hp pow hl pl (bhc_assoc w bc cm dm) bu lr nz
  exact am_compose w uv vr ur

#print axioms bsl_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
