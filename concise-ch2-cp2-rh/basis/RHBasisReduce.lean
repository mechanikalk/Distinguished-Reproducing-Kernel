import RHBasisRemainder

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- The highest weight of any solution is determined by its top row.
    Removing its contribution yields a solution for the lower rows. -/
theorem basis_reduce (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (sum : IndexSum Q o I H)
    (lower : ∀ i, I i → rc_count Q e o i ∧ ¬ Within Q e o n i)
    (vec : BasisVector Q e o (fun i => I i ∨ i = n) C)
    (exp : BasisExpansion Q e o (fun i => I i ∨ i = n) (SumNext Q H n) C A)
    (cy : C n y) (pivot : BasisEntry Q e o n n d) (ad : am_mul Q e o a d y) :
    A n a ∧ BasisExpansion Q e o I H (BasisRemainder Q e o C n a) A := by
  have top := exp.1 n (.inr rfl)
  have low : BasisVector Q e o I A := fun i hi => exp.1 i (.inl hi)
  have idx := fun i hi => (lower i hi).1
  obtain ⟨u,v,hu,⟨b,k,hb,hk,bk⟩,uv⟩ := exp.2 n (.inr rfl) y cy
  have uo := basis_read_unique w pin sum idx low hu (basis_lower_zero w pin hn sum lower low)
  have vy := (rc_add_zero w uo).mp (an_swap w uv)
  have kd := basis_entry_unique w pin hn hk pivot
  subst k
  have rd := zr_axis w (basis_entry_rational w hn pivot)
  have ba := (am_cancel w (basis_pivot w pin hn pivot) (aq_comm w bk rd)
    (aq_comm w ad rd)).mpr vy
  have eq := pin (rw_exact pin (ad_axis w ad)) ba
  subst b
  refine ⟨hb,low,?_⟩
  have rat := basis_remainder w pin hn idx (C:=C) (fun i hi => vec i (.inl hi)) (top.2.1 a hb)
  intro j hj t ht
  have rt := zr_axis w ((rat j hj).2.1 t ht)
  obtain ⟨z,r,s,cz,hr,ar,st⟩ := ht
  obtain ⟨p,q,hp,⟨a',r',ha',hr',ar'⟩,pq⟩ := exp.2 j (.inl hj) z cz
  have ea := top.2.2 a' a ha' hb
  have er := basis_entry_unique w pin hn hr' hr
  subst a'
  subst r'
  have qs := am_congr w ar' ar am_refl am_refl
  have pt := pin (rw_exact pin rt) ((an_group w).cancel
    ((ag_rows w qs am_refl am_refl).mp (an_swap w pq)) st am_refl)
  subst p
  exact hp

/-- The extended graph uses the solved coefficient only at the fresh
    index. No choice of a total function outside the interval is needed. -/
def BasisExtend (I : X → Prop) (A : X → X → Prop) (n a i b : X) :=
  (I i ∧ A i b) ∨ (i = n ∧ b = a)

theorem basis_extend_entry (fresh : ¬ I n) (hi : I i) :
    BasisExtend I A n a i b ↔ A i b :=
  ⟨fun h => (h.resolve_right (fun eq => fresh (eq.1 ▸ hi))).2,fun h => .inl ⟨hi,h⟩⟩

theorem basis_extend_vector (fresh : ¬ I n)
    (vec : BasisVector Q e o I A) (ha : ZRational Q e o a) :
    BasisVector Q e o (fun i => I i ∨ i = n) (BasisExtend I A n a) := by
  intro i hi
  rcases hi with old|eq
  · obtain ⟨⟨b,ab⟩,rat,one⟩ := vec i old
    exact ⟨⟨b,(basis_extend_entry fresh old).mpr ab⟩,
      fun x h => rat x ((basis_extend_entry fresh old).mp h),
      fun x y h g => one x y ((basis_extend_entry fresh old).mp h)
        ((basis_extend_entry fresh old).mp g)⟩
  subst i
  have only : ∀ b, BasisExtend I A n a n b → b = a :=
    fun _ h => (h.resolve_left (fun old => fresh old.1)).2
  exact ⟨⟨a,.inr ⟨rfl,rfl⟩⟩,fun b h => (only b h).symm ▸ ha,
    fun x y h g => (only x h).trans (only y g).symm⟩

#print axioms basis_reduce
#print axioms BasisExtend
#print axioms basis_extend_entry
#print axioms basis_extend_vector
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
