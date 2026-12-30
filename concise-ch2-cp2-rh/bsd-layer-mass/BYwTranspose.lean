import BYwTranspose2
import BYwBudget1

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Read the fees by columns. Each column through u is bounded by
    the counts of sources hit by the divisor and its square. -/
theorem byw_cell_rule (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (hn : rc_count Q e o n)
    (hr : rc_count Q e o r) (hd : rc_count Q e o d)
    (sn : am_mul Q e o s n u) (rr : am_mul Q e o r r u) (dd : am_mul Q e o d d r)
    (ke : IntrinsicSum Q k e α) (al : am_mul Q e o α l β) (bn : am_mul Q e o β n a)
    (kd : IntrinsicSum Q k d γ) (gl : am_mul Q e o γ l b) :
    BYwRule Q e o (fun p v => BOScan Q e o (fun i y => BYwCell Q e o J k l s i p y) o n v)
      a b J u := by
  intro p j z hp np _ root scan
  obtain ⟨q,_,pp⟩ := cd_mul w hp hp
  refine ⟨fun low => byw_cell_idle w hJ hl root pp (.inl low) scan,?_⟩
  intro m t x y v gt jj mj tz mb av
  rcases cd_decide w root.1 hl with jl|miss
  · obtain ⟨g,_,kl⟩ := cd_mul w hk hl
    obtain ⟨c,hc,jc⟩ := cd_trans w jl ⟨k,hk,aq_comm w kl (cd_axis w hl)⟩
    obtain ⟨_,_,_,_,first,second,ch,li,sum⟩ :=
      byw_cell_sum w hJ hk hl hs hn hp np root pp gt jl kl jc hc scan
    exact byw_charge w hs ns hn hr hd hk hl hp sn rr dd pp root jj mj jc kl
      first second ch li sum ke al bn kd gl mb av tz
  have xo := (am_zero w tz).mpr (.inr (byw_cell_idle w hJ hl root pp (.inr miss) scan))
  have ha := count_mul w (count_mul w (rc_succ hk ke) hl al) hn bn
  have hb := count_mul w (count_add w hk hd kd) hl gl
  have hy := count_mul w (count_mul w root.1 root.1 jj) hb mb
  exact ⟨v,count_add w ha hy av,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩

/-- The sum of line debts is exactly the sum of the bounded columns.
    Both scans use every entry in the original rectangle once. -/
theorem byw_transpose (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hk : rc_count Q e o k) (hl : rc_count Q e o l)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (hn : rc_count Q e o n)
    (hr : rc_count Q e o r) (hd : rc_count Q e o d)
    (sn : am_mul Q e o s n u) (rr : am_mul Q e o r r u) (dd : am_mul Q e o d d r)
    (ke : IntrinsicSum Q k e α) (al : am_mul Q e o α l β) (bn : am_mul Q e o β n a)
    (kd : IntrinsicSum Q k d γ) (gl : am_mul Q e o γ l b)
    (read : BOScan Q e o (BYwLine Q e o J k l u s) o n z) :
    ∃ G, BOData Q e o G ∧
      (∀ p v, rc_count Q e o p → ¬ SameRow Q p o → G p v → rc_count Q e o v) ∧
      BYwRule Q e o G a b J u ∧ BOScan Q e o G o u z := by
  obtain ⟨data,last⟩ := byw_cell_swap w hJ hk hl hs hn (count_mul w hs hn sn) read
  exact ⟨_,data,
    fun _ _ hp np scan => bsz_div_scan w (fun _ _ _ _ => byw_cell_count w hJ hk hl hs hp np) scan,
    byw_cell_rule w hJ hk hl hs ns hn hr hd sn rr dd ke al bn kd gl,last⟩

#print axioms byw_cell_rule
#print axioms byw_transpose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
