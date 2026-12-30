import CountFactors

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The support of the simultaneous record is exactly the set of prime
    divisors. One direction removes a prescribed step, the other locates
    a step whose image of the unit agrees with the tested row. -/
theorem multiplicity_support (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (t : CountMultiplicity Q e o p x n) :
    CountDvd Q e o p x ↔ ¬ SameRow Q n o := by
  constructor
  · rintro ⟨a,ha,pa⟩ no
    obtain ⟨j,k,tj,hit,jk⟩ := tally_strip w (hit_weight w p) t hp ha pa
    have ke := (hit.resolve_right (fun bad => bad.1 am_refl)).2
    exact roc_live w (tally_output w (hit_weight w p) tj)
      ((ag_rows w am_refl ke am_refl).mp jk) no
  refine tally_induct w t (fun a j => (¬ SameRow Q j o) → CountDvd Q e o p a) ?_ ?_
  · exact fun _ _ _ jo nj => (nj jo).elim
  intro q a b j k l hq hit ta ih qa jk nl
  have ha := (tally_input w ta).1
  rcases hit with ⟨qp,_⟩|⟨_,ko⟩
  · exact ⟨a,ha,am_move w qa qp am_refl am_refl⟩
  have jl := (rc_add_zero w ko).mp jk
  exact cd_trans w (ih (fun jo => nl (am_trans (am_rev jl) jo)))
    ⟨q,hq.1,aq_comm w qa (cd_axis w ha)⟩

def MultiplicityOrder (Q : X → X → Prop) (e o x y : X) : Prop :=
  ∀ p j k, CountPrime Q e o p → CountMultiplicity Q e o p x j →
    CountMultiplicity Q e o p y k → Within Q e o j k

theorem multiplicity_forward (w : rw_marked Q e o f M D P)
    (d : CountDvd Q e o x y) : MultiplicityOrder Q e o x y := by
  obtain ⟨a,ha,xa⟩ := d
  intro p j k _ tj tk
  have na := fun ao => (tally_input w tk).2 ((am_zero w xa).mpr (.inr ao))
  obtain ⟨l,tl⟩ := tally_exists w (hit_weight w p) ha na
  obtain ⟨r,jl⟩ := (an_group w).reversible.toProbeSum.total j l
  have rk := tally_unique w (hit_weight w p) (tally_product w tj tl xa jl) tk
  exact ⟨l,tally_output w (hit_weight w p) tl,(ag_rows w am_refl am_refl rk).mp jl⟩

theorem multiplicity_cancel (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pa : am_mul Q e o p a x)
    (pb : am_mul Q e o p b y) (xy : MultiplicityOrder Q e o x y) :
    MultiplicityOrder Q e o a b := by
  intro q n m hq tn tm
  obtain ⟨k,_,hit,_⟩ := hit_weight w q p hp
  have g := an_group w
  obtain ⟨i,nk⟩ := g.reversible.toProbeSum.total n k
  obtain ⟨j,mk⟩ := g.reversible.toProbeSum.total m k
  obtain ⟨d,hd,id'⟩ := xy q i j hq (tally_push w hp hit tn pa nk) (tally_push w hp hit tm pb mk)
  obtain ⟨r,nd⟩ := g.reversible.toProbeSum.total n d
  have rm := g.cancel (az_rotate w (an_swap w nk) nd id') (an_swap w mk) am_refl
  exact ⟨d,hd,(ag_rows w am_refl am_refl rm).mp nd⟩

/-- Compare two endpoints by every prime coordinate. Positivity excludes
    zero, where the product paths do not start or end. -/
theorem multiplicity_order (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) :
    CountDvd Q e o x y ↔ MultiplicityOrder Q e o x y := by
  refine ⟨multiplicity_forward w,?_⟩
  refine count_prime_induction w hx nx (fun a => ∀ b, rc_count Q e o b →
    (¬ SameRow Q b o) → MultiplicityOrder Q e o a b → CountDvd Q e o a b) ?_ ?_ y hy ny
  · exact fun _ ae _ hb _ _ => ⟨_,hb,am_move w am_one_left (am_rev ae) am_refl am_refl⟩
  intro p a x hp ha na ih pa y hy ny order
  have live := aq_live w pa hp.2.1 na
  obtain ⟨n,tn⟩ := tally_exists w (hit_weight w p) (count_mul w hp.1 ha pa) live
  obtain ⟨m,tm⟩ := tally_exists w (hit_weight w p) hy ny
  have nn := (multiplicity_support w hp tn).mp ⟨a,ha,pa⟩
  obtain ⟨d,hd,nd⟩ := order p n m hp tn tm
  have nm : ¬ SameRow Q m o := by
    intro mo
    exact nn (ro_proper w (roc_nonnegative w (tally_output w (hit_weight w p) tn))
      (roc_nonnegative w hd) ((ag_rows w am_refl am_refl mo).mp nd)).1
  obtain ⟨b,hb,pb⟩ := (multiplicity_support w hp tm).mpr nm
  have nb := fun bo => ny ((am_zero w pb).mpr (.inr bo))
  obtain ⟨r,hr,ar⟩ := ih b hb nb (multiplicity_cancel w hp pa pb order)
  exact ⟨r,hr,am_compose w pa ar pb⟩

variable {F G : X → X → Prop}

theorem factorization_order (w : rw_marked Q e o f M D P)
    (t : CountFactorization Q e o x F) (s : CountFactorization Q e o y G) :
    CountDvd Q e o x y ↔
      ∀ p n m, CountPrime Q e o p → F p n → G p m → Within Q e o n m := by
  obtain ⟨hx,nx⟩ := factorization_input w t
  obtain ⟨hy,ny⟩ := factorization_input w s
  have test := multiplicity_order w hx nx hy ny
  exact ⟨fun div p n m hp fn' gm => test.mp div p n m hp
    ((factorization_reads w t p n).mp fn') ((factorization_reads w s p m).mp gm),
    fun h => test.mpr (fun p n m hp tn tm => h p n m hp
      ((factorization_reads w t p n).mpr tn) ((factorization_reads w s p m).mpr tm))⟩

theorem factorization_iff (w : rw_marked Q e o f M D P)
    (t : CountFactorization Q e o x F) (s : CountFactorization Q e o y G) :
    SameRow Q x y ↔ ∀ p n, CountPrime Q e o p → (F p n ↔ G p n) := by
  refine ⟨fun xy p n _ => factorization_unique w t s xy p n,?_⟩
  intro h
  apply cd_antisymm w
  · apply (factorization_order w t s).mpr
    intro p n m hp fn' gm
    have tn := (factorization_reads w s p n).mp ((h p n hp).mp fn')
    have tm := (factorization_reads w s p m).mp gm
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (tally_unique w (hit_weight w p) tn tm)⟩
  apply (factorization_order w s t).mpr
  intro p n m hp gn fm
  have tn := (factorization_reads w t p n).mp ((h p n hp).mpr gn)
  have tm := (factorization_reads w t p m).mp fm
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (tally_unique w (hit_weight w p) tn tm)⟩

#print axioms multiplicity_support
#print axioms MultiplicityOrder
#print axioms multiplicity_forward
#print axioms multiplicity_cancel
#print axioms multiplicity_order
#print axioms factorization_order
#print axioms factorization_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
