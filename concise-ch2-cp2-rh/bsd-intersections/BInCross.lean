import BInLayerLine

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

theorem bin_layer_cases (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hk : Whole Q e o k) (live : BULive Q e o A B x) :
    BPoFamily Q e o A B n k x ∨ ¬ BPoFamily Q e o A B n k x := by
  obtain ⟨_,pt⟩ := live
  obtain ⟨v,kx,_⟩ := am_total w (am_star_axis w (whole_real w hk)) x
  rcases bpo_parity w prime (zr_mul w (zr_whole w hk) pt.1 kx) with
    ⟨b,a,hb,bv,ha,oa⟩|⟨b,a,hb,ob,bv,_,ea⟩
  · exact .inl ⟨⟨_,pt⟩,v,b,a,kx,hb,bv,ha,oa⟩
  exact .inr (fun hit => bin_unit_at w prime hk pt.1 hit.2 kx (bpo_convert w prime hb ob bv ea))

/-- The third position on a secant of P_k belongs to P_(2k) just
    when both ends give the same answer at 2k. Both signs work. -/
theorem bin_cross (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hk : Whole Q e o k) (ek : BPEven Q e o n k) (nk : am_mul Q e o n k l)
    (px : BPoFamily Q e o A B n k x) (py : BPoFamily Q e o A B n k y)
    (ne : ¬ SameRow Q x y) (line : BULine Q e o A B x y z) :
    BPoFamily Q e o A B n l z ↔ (BPoFamily Q e o A B n l x ↔ BPoFamily Q e o A B n l y) := by
  have hl := whole_mul w (.inl prime.1) hk nk
  have deep := bpo_closed w two prime hA hB hl ⟨k,hk,nk⟩
  constructor
  · intro pz
    obtain ⟨xy,yx⟩ := bpo_back w line pz
    exact ⟨xy _ deep (fun _ h => h),yx _ deep (fun _ h => h)⟩
  intro same
  rcases bin_layer_cases w prime hl px.1 with xhit|no
  · exact deep.2.2 x y z xhit (same.mp xhit) line
  have live := (bu_live_closed w).2.2 x y z px.1 py.1 line
  rcases bin_layer_cases w prime hl live with zhit|miss
  · exact zhit
  obtain ⟨a,pt⟩ := px.1
  obtain ⟨b,other⟩ := py.1
  obtain ⟨c,last⟩ := live
  have rk := am_star_axis w (whole_real w hk)
  obtain ⟨X₁,kx,_⟩ := am_total w rk x
  obtain ⟨Y₁,ky,_⟩ := am_total w rk y
  obtain ⟨Z₁,kz,_⟩ := am_total w rk z
  have cx := bin_layer_clear w prime hk nk pt.1 (fun h => no ⟨⟨a,pt⟩,h⟩) kx
  have cy := bin_layer_clear w prime hk nk other.1 (fun h => no (same.mpr ⟨⟨b,other⟩,h⟩)) ky
  have cz := bin_layer_clear w prime hk nk last.1 (fun h => miss ⟨⟨c,last⟩,h⟩) kz
  rcases hs_row_cases w x z with xz|apart
  · have yz := fun yz => ne (am_trans xz (am_rev yz))
    obtain ⟨m,d,s,t,rm,rd,first,second,third,xy,sz,mm⟩ := line
    have rev : BULine Q e o A B y x z :=
      ⟨m,d,s,t,rm,rd,second,first,third,an_swap w xy,sz,mm⟩
    exact (bin_layer_line w two prime hA hB hk ek other.1 pt.1 py.2 px.2 ky kx kz cy cx cz rev yz).elim
  exact (bin_layer_line w two prime hA hB hk ek pt.1 other.1 px.2 py.2 kx ky kz cx cy cz line apart).elim

#print axioms bin_layer_cases
#print axioms bin_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
