import BranchQueryChoice

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- A count below a successor lies below its predecessor or agrees
    with that predecessor. Remove one unit from the positive gap. -/
theorem branch_cut_successor (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (step : IntrinsicSum Q p e d)
    (hi : rc_count Q e o i) (lt : ro_less Q e o i d) :
    ro_less Q e o i p ∨ SameRow Q i p := by
  obtain ⟨g,hg,live,ig⟩ := (roc_gap w hi (rc_succ hp step)).mp lt
  rcases rc_cases hg with zero|⟨j,hj,jg⟩
  · exact (live zero).elim
  obtain ⟨u,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have up := rc_injective w ((rc_add_step w jg ij).mp ig) step am_refl
  have sum := (ag_rows w am_refl am_refl up).mp ij
  rcases rc_cases hj with zero|⟨b,hb,bj⟩
  · exact .inr ((rc_add_zero w zero).mp sum)
  exact .inl ((roc_gap w hi hp).mpr ⟨j,hj,roc_live w hb bj,sum⟩)

/-- Remove one table up to agreement. If the deleted index lies
    below the last row, put every table from that last row in its
    place. This works for all names of the row and of the table. -/
theorem branch_delete (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ d, rc_count Q e o d → ∀ F, indexed d F → ∀ A, F A →
      ∃ p, rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
        indexed p (fun U => F U ∧ ¬ equal A U) := by
  intro equal indexed d hd F
  rintro ⟨I,full,onto,faith⟩ A a
  obtain ⟨k,ka⟩ := (onto A).mp a
  obtain ⟨hk,kd,pin⟩ := faith k A ka
  rcases rc_cases hd with zero|⟨p,hp,step⟩
  · have dk : IntrinsicSum Q d k k := an_swap w ((rc_add_zero w zero).mpr am_refl)
    exact (branch_lower w hd hk dk kd).elim
  let J := fun i U => rc_count Q e o i ∧ ro_less Q e o i p ∧
    ((¬ SameRow Q i k ∧ I i U) ∨ (SameRow Q i k ∧ ∃ l, SameRow Q l p ∧ I l U))
  have mixed {i j l : X} {U V : X → X → Prop}
      (lt : ro_less Q e o i p) (ne : ¬ SameRow Q i k) (u : I i U)
      (jk : SameRow Q j k) (lp : SameRow Q l p) (v : I l V) :
      ¬ SameRow Q i j ∧ ¬ equal U V :=
    ⟨fun ij => ne (am_trans ij jk),
     fun eq => ro_strict w lt (am_trans (((faith i U u).2.2 l V v).mpr eq) lp)⟩
  refine ⟨p,hp,step,J,?_,?_,?_⟩
  · intro i hi lt
    have split : SameRow Q i k ∨ ¬ SameRow Q i k := by
      rcases ro_total w (rc_self w hi) (rc_self w hk) with eq|low|high
      · exact .inl eq
      · exact .inr (ro_strict w low)
      exact .inr (fun h => ro_strict w high (am_rev h))
    rcases split with ik|ne
    · obtain ⟨U,u⟩ := full p hp (roc_next w step)
      exact ⟨U,hi,lt,.inr ⟨ik,p,am_refl,u⟩⟩
    obtain ⟨U,u⟩ := full i hi (ro_trans w lt (roc_next w step))
    exact ⟨U,hi,lt,.inl ⟨ne,u⟩⟩
  · intro U
    constructor
    · rintro ⟨u,diff⟩
      obtain ⟨j,v⟩ := (onto U).mp u
      obtain ⟨hj,jd,_⟩ := faith j U v
      have ne : ¬ SameRow Q j k := fun jk => diff ((pin j U v).mp (am_rev jk))
      rcases branch_cut_successor w hp step hj jd with low|jp
      · exact ⟨j,hj,low,.inl ⟨ne,v⟩⟩
      have low := (branch_cut_successor w hp step hk kd).resolve_right
        (fun kp => ne (am_trans jp (am_rev kp)))
      exact ⟨k,hk,low,.inr ⟨am_refl,j,jp,v⟩⟩
    rintro ⟨i,_,lt,h⟩
    rcases h with ⟨ne,u⟩|⟨ik,l,lp,u⟩
    · exact ⟨(onto U).mpr ⟨i,u⟩,fun eq => ne (am_rev ((pin i U u).mpr eq))⟩
    exact ⟨(onto U).mpr ⟨l,u⟩,fun eq =>
      ro_strict w lt (am_trans ik (am_trans ((pin l U u).mpr eq) lp))⟩
  rintro i U ⟨hi,lt,h⟩
  refine ⟨hi,lt,?_⟩
  rintro j V ⟨_,lt',h'⟩
  rcases h with ⟨ne,u⟩|⟨ik,l,lp,u⟩
  · rcases h' with ⟨_,v⟩|⟨jk,b,bp,v⟩
    · exact (faith i U u).2.2 j V v
    have bad := mixed lt ne u jk bp v
    exact ⟨fun ij => (bad.1 ij).elim,fun eq => (bad.2 eq).elim⟩
  rcases h' with ⟨ne,v⟩|⟨jk,b,bp,v⟩
  · have bad := mixed lt' ne v ik lp u
    exact ⟨fun ij => (bad.1 (am_rev ij)).elim,fun eq => (bad.2 (fun x y => (eq x y).symm)).elim⟩
  exact ⟨fun _ => ((faith l U u).2.2 b V v).mp (am_trans lp (am_rev bp)),
    fun _ => am_trans ik (am_rev jk)⟩

/-- At a power of the doubled unit, omitting any one table leaves
    exactly the predecessor count of distinct tables at this level. -/
theorem branch_omit (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ R A, level d R A →
      ∃ p, rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
        ∃ I : X → (X → X → Prop) → Prop,
          (∀ i, rc_count Q e o i → ro_less Q e o i p → ∃ U, I i U) ∧
          (∀ U, (level d R U ∧ ¬ equal A U) ↔ ∃ i, I i U) ∧
          ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i p ∧
            ∀ j V, I j V → (SameRow Q i j ↔ equal U V) := by
  intro equal move stage level t n d two power R A a
  obtain ⟨x,ax,live,ex,_⟩ := branch_lift w ee a.1
  obtain ⟨I,full,onto,faith⟩ := branch_tables w two power ax live
  have index (U : X → X → Prop) : level d R U ↔ ∃ i, I i U := by
    refine Iff.trans ?_ (onto U)
    constructor
    · rintro ⟨_,y,ey,s,b,eb,by'⟩
      exact ⟨s,b,eb,rpow_move w by' am_refl am_refl (fun i => (ey i).symm.trans (ex i))⟩
    exact fun u => ⟨a.1,x,ex,u⟩
  exact branch_delete w d (branch_count w two power).1 (level d R) ⟨I,full,index,faith⟩ A a

#print axioms branch_cut_successor
#print axioms branch_delete
#print axioms branch_omit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
