import BAReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F G H : X → X → Prop}
variable {e o f h : X}

/-- Compare each product p m with its cofactor m and the reading
    at m divided by p, using zero when the division misses. -/
def BBEdges (Q : X → X → Prop) (e o h : X) (H F : X → X → Prop) : Prop :=
  ∀ p m n x y z, CountPrime Q e o p → rc_count Q e o m → ¬ SameRow Q m o →
    am_mul Q e o p m n → F n x → F m y → BKStride Q e o F p m z →
    (CountDvd Q e o p h → SameRow Q x o) ∧
    (¬ CountDvd Q e o p h → ∀ a, H p a → ∃ l r, am_mul Q e o p z l ∧
      am_mul Q e o a y r ∧ IntrinsicSum Q x l r)

/-- Any disagreement forces the prime to be retained. Its two smaller
    readings agree by descent, and one shared prime value suffices. -/
theorem bb_unique (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (one : F e e) (unit : G e e)
    (supply : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → ∃ a, H p a)
    (left : BBEdges Q e o h H F) (right : BBEdges Q e o h H G) :
    BOAgree Q e o F G := by
  intro i x y hi ni fx gy
  refine row_count_descent w (fun n => ∀ u v, ¬ SameRow Q n o → F n u → G n v →
    SameRow Q u v) ?_ hi x y ni fx gy
  intro n hn ih u v nn fu gv
  rcases hs_row_cases w n e with ne|different
  · exact am_trans (data.2.2 n e u e hn nn ne fu one)
      (am_rev (out.2.2 n e v e hn nn ne gv unit))
  obtain ⟨p,hp,m,hm,pm⟩ := count_prime_factor w hn nn different
  have nm := fun mo => nn ((am_zero w pm).mpr (.inr mo))
  have mn := cd_drop w hm hp.1 nn (aq_comm w pm (cd_axis w hm)) hp.2.2.1
  obtain ⟨b,fb⟩ := data.1 m hm nm
  obtain ⟨c,gc⟩ := out.1 m hm nm
  have bc := ih m hm mn b c nm fb gc
  obtain ⟨z,t,fz,gt,zt⟩ : ∃ z t, BKStride Q e o F p m z ∧
      BKStride Q e o G p m t ∧ SameRow Q z t := by
    rcases cd_decide w hp.1 hm with ⟨d,hd,pd⟩|miss
    · have nd := fun do' => nm ((am_zero w pd).mpr (.inr do'))
      have dm := divisor_within w hd nm ⟨p,hp.1,aq_comm w pd (cd_axis w hd)⟩
      obtain ⟨z,dz⟩ := data.1 d hd nd
      obtain ⟨t,dt⟩ := out.1 d hd nd
      exact ⟨z,t,.inl ⟨d,hd,pd,dz⟩,.inl ⟨d,hd,pd,dt⟩,
        ih d hd (bh_then w dm mn) z t nd dz dt⟩
    exact ⟨o,o,.inr ⟨miss,am_refl⟩,.inr ⟨miss,am_refl⟩,am_refl⟩
  have l := left p m n u b z hp hm nm pm fu fb fz
  have r := right p m n v c t hp hm nm pm gv gc gt
  refine (hs_row_cases w u v).resolve_right ?_
  intro disagree
  have keep : ¬ CountDvd Q e o p h :=
    fun hit => disagree (am_trans (l.1 hit) (am_rev (r.1 hit)))
  obtain ⟨a,pa⟩ := supply p hp keep
  obtain ⟨j,k,pz,ab,uj⟩ := l.2 keep a pa
  obtain ⟨s,q,pt,ac,vs⟩ := r.2 keep a pa
  have js := am_congr w pz pt am_refl zt
  exact disagree ((an_group w).cancel (an_swap w ((ag_rows w am_refl js am_refl).mp uj))
    (an_swap w vs) (am_congr w ab ac am_refl bc))

#print axioms BBEdges
#print axioms bb_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
