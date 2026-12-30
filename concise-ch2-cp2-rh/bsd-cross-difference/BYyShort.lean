import BYyShortCell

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

/-- One insertion removes a single surviving position. An unrepresented
    pair or a repeated position leaves both outputs unchanged. -/
theorem byy_short_change (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (list : BCuList Q e o A B i F) (pt : BUPoint Q e o A B x y)
    (read : BARead Q e o A B p F c d) :
    BARead Q e o A B p (BVInsert Q F x y) c d ∨
      ∃ a b, BARead Q e o A B p (BVInsert Q F x y) a b ∧ IntrinsicSum Q a e c := by
  obtain ⟨m,pp,scan⟩ := read
  rcases byy_short_cell w hA hB hp pp pt with ⟨t,cell,ht,nt,tm,hit⟩|absent
  · rcases byy_short_marks w hA hB hp list t with marked|new
    · have no : ¬ BVLeft Q e o A B p F t := fun good => good.2 marked
      refine .inl ⟨m,pp,bv_scan scan ?_⟩
      intro s
      have cut := bv_cut (A:=A) (B:=B) (F:=F) w hp pp cell s
      exact ⟨fun good => cut.mp ⟨good,fun st => no (bv_left_move w good st)⟩,
        fun yes => (cut.mpr yes).1⟩
    have seen : BQSeen Q e o (BVLeft Q e o A B p F) m t := ⟨ht,nt,tm,hit,new⟩
    obtain ⟨a,b,rest,ae⟩ := bt_take w scan (fun _ _ => bv_left_move w) seen
    exact .inr ⟨a,b,⟨m,pp,bv_scan rest (bv_cut w hp pp cell)⟩,ae⟩
  refine .inl ⟨m,pp,bv_scan scan ?_⟩
  intro s
  exact ⟨fun yes => ⟨yes.1,fun mark => yes.2 (((blf_mark w).mp mark).resolve_right (absent s))⟩,
    fun yes => ⟨yes.1,fun mark => yes.2 ((blf_mark w).mpr (.inl mark))⟩⟩

/-- Count the actual loss at any prime, with no exclusion on denominators
    or collisions. Its addition restores the unmarked affine count. -/
theorem byy_short (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (list : BCuList Q e o A B i F) :
    ∃ a b c d j, BARead Q e o A B p (fun _ _ => False) a b ∧
      BARead Q e o A B p F c d ∧ rc_count Q e o j ∧
      Within Q e o j i ∧ IntrinsicSum Q c j a := by
  obtain ⟨_,grid,_,_⟩ := bu_count w hA hB hp
  obtain ⟨m,a,b,pp,scan,_⟩ := bv_first grid
  have base : BARead Q e o A B p (fun _ _ => False) a b := ⟨m,pp,scan⟩
  have all := list (fun k H => BCuList Q e o A B k H ∧ ∃ c d j,
    BARead Q e o A B p H c d ∧ rc_count Q e o j ∧ Within Q e o j k ∧
      IntrinsicSum Q c j a)
  have result : BCuList Q e o A B i F ∧ ∃ c d j,
      BARead Q e o A B p F c d ∧ rc_count Q e o j ∧ Within Q e o j i ∧
        IntrinsicSum Q c j a := by
    refine all ?_ ?_
    · exact fun k ko => ⟨bcu_empty ko,a,b,k,base,rc_null ko,bo_inside w,
        (rc_add_zero w ko).mpr am_refl⟩
    rintro k l H x y ⟨prev,c,d,j,read,hj,jk,cj⟩ kl pt fresh
    refine ⟨bcu_insert prev kl pt fresh,?_⟩
    rcases byy_short_change w hA hB hp prev pt read with same|⟨r,s,rest,re⟩
    · exact ⟨c,d,j,same,hj,within_trans w jk ⟨e,count_one w,kl⟩,cj⟩
    obtain ⟨u,je⟩ := (an_group w).reversible.toProbeSum.total j e
    obtain ⟨v,hv,jv⟩ := jk
    exact ⟨r,s,u,rest,rc_succ hj je,⟨v,hv,bp_swap w jv kl je⟩,az_rotate w re (an_swap w je) cj⟩
  obtain ⟨c,d,j,read,hj,ji,cj⟩ := result.2
  exact ⟨a,b,c,d,j,base,read,hj,ji,cj⟩

#print axioms byy_short_change
#print axioms byy_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
