import BEnTrack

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

/-- The same scan supplies both estimates. The only bound on the signed
    entries is on their actual second sums through this endpoint. -/
theorem ben_run (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hB : rc_count Q e o B) (hc : rc_count Q e o c)
    (bb : am_mul Q e o b b s) (bB : am_mul Q e o b B k) (BB : am_mul Q e o B B r)
    (mag : ∀ i t, rc_count Q e o i → ¬ SameRow Q i o → H i t → BSmSize Q e o F i t)
    (cap : ∀ i a x, rc_count Q e o i → Within Q e o i n →
      BOTotal Q e o F i a → am_mul Q e o s a x → Box Q e o x c)
    (scan : BOScan Q e o H o n v) : BEnAt Q e o F s c k r n v := by
  refine scan (fun i t => Within Q e o i n → BEnAt Q e o F s c k r i t)
    (fun _ _ io vo _ => ben_begin w (count_mul w hb hb bb) hc (count_mul w hb hB bB)
      (count_mul w hB hB BB) io vo) ?_ (bo_inside w)
  intro i j t u hi ih ij next jn
  obtain ⟨_,x,entry,tx⟩ := next.resolve_right (fun no => no.1 (cd_zero w (rc_succ hi ij) am_refl))
  have small := within_trans w (show Within Q e o i j from ⟨e,count_one w,ij⟩) jn
  exact ben_next w hb hB hc bb bB BB hi ij (ih small)
    (fun a m => cap i a m hi small) (mag _ _ (rc_succ hi ij) (roc_live w hi ij) entry) tx

/-- Multiplication by the very quotient used in the signed row commutes
    with taking the magnitude. -/
theorem ben_slice (w : rw_marked Q e o f M D P)
    (entry : BSpSlice Q e o (BSmSize Q e o G) l i t) :
    BSmSize Q e o (BSpSlice Q e o G l) i t := by
  obtain ⟨q,u,hq,iq,⟨hu,p,fp,sign⟩,qu⟩ := entry
  obtain ⟨z,qp,_⟩ := am_total w (cd_axis w hq) p
  refine ⟨count_mul w hq hu qu,z,⟨q,p,hq,iq,fp,qp⟩,?_⟩
  rcases sign with pu|up
  · exact .inl (am_congr w qp qu am_refl pu)
  exact .inr (ag_distrib w up qu qp (am_zero_right w (cd_axis w hq)))

theorem ben_square_same (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (first : BOScan Q e o (BEnSquare Q e o (BSpSlice Q e o G l)) o n x)
    (last : BOScan Q e o (BEnSquare Q e o (BSpSlice Q e o G l)) o n y) :
    SameRow Q x y := by
  refine bo_prefix w am_refl ?_ first last am_refl
  rintro i j u v _ _ _ ij ⟨p,fp,pp⟩ ⟨q,fq,qq⟩
  have pq := bcn_mean_equal w data ij fp fq
  exact am_congr w pp qq pq pq

#print axioms ben_run
#print axioms ben_slice
#print axioms ben_square_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
