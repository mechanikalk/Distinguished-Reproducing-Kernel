import ThermalSight
import ThermalSymmetry
import ThermalException

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}

/-- One solution of the original return laws. The exceptional scalar
    pair, the rows which the two faces emit, and the generated stages
    use exactly the same tables and origin throughout. -/
theorem thermal_sight_from_datum (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L,
    Origin Q o ∧ rax_solution Q e K L ∧
    let F := PairedOutputs Q e o K L
    let H := ReachedRows Q e o K L
    let T := thermal_rebuild_trace F H
    let V := F (SameRow Q e)
    let W := F V
    let answers := fun (U : X → Prop) t => ∃ x, U x ∧ LabelMate K L e x t
    let result :=
      SightLaws Q e o K L ∧
      -- The order on whole stages survives both tests and replacement.
      (∀ n U j B, PairedAfter Q e o K L n U → PairedAfter Q e o K L j B →
        ((∀ z, U z → B z) ↔ ∀ t, TableLabels K L t → answers U t → answers B t) ∧
        ((∀ z, U z → B z) ↔ ∀ z, F U z → F B z)) ∧
      -- The global actions carrying a stage into itself fix every reached row.
      (∀ n U, PairedAfter Q e o K L n U → ∀ R, TableAction K R ∨ TableAction L R →
        ((∀ x y, R x y → U x → U y) ↔ R e e) ∧
        (R e e ↔ ∀ x y, H x → R x y → SameRow Q x y)) ∧
      ∃ a b k l h i j,
        -- Distinct pairings a,b give the same full cell at the unit.
        Aligned Q e a ∧ Aligned Q e b ∧ ¬ SameRow Q a b ∧
        IntrinsicSum Q a b o ∧ am_star Q e o a b ∧ am_mul Q e o a b j ∧
        IntrinsicSum Q e e i ∧ IntrinsicSum Q i e j ∧ hs_cube Q e o i h ∧
        IntrinsicSum Q h k o ∧ am_mul Q e o k l e ∧
        K a e k ∧ L a e l ∧ SameCell K L a e b e ∧
        (∀ A, SingleFact Q e o K L A ↔ ScalarFact Q e A ∧ (A a ↔ A b)) ∧
        -- The first generated diagonal h distinguishes a,b and completes every scalar test.
        K e e h ∧ ¬ SameCell K L a h b h ∧
        (∀ x y, Aligned Q e x → Aligned Q e y →
          (SameRow Q x y ↔ SameCell K L x e y e ∧ SameCell K L x h y h)) ∧
        (∀ n U, PairedAfter Q e o K L n U →
          F U h ∧ (U h ↔ ∃ t, U t ∧ ¬ SameRow Q e t) ∧
          (U h ↔ ∃ t, U t ∧ ¬ SameCell K L a t b t) ∧
          (U h ↔ ∀ x y, Aligned Q e x → Aligned Q e y →
            (SameRow Q x y ↔ ∀ t, U t → SameCell K L x t y t))) ∧
        -- The test l first succeeds at W and stays positive thereafter.
        PairedAfter Q e o K L e V ∧ PairedAfter Q e o K L i W ∧
        V h ∧ ¬ V k ∧ W k ∧ H h ∧ H k ∧
        (∀ U : X → Prop, U h → ∃ u v,
          MatchedRows Q e o K L U u ∧ MatchedRows Q e o K L U v ∧ L u v k) ∧
        TableLabels K L l ∧ LabelMate K L e k l ∧ ¬ answers V l ∧ answers W l ∧
        (∀ n U, PairedAfter Q e o K L n U →
          (answers U l ↔ U k) ∧ (U k ↔ ∀ z, W z → U z)) ∧
        -- The same two outputs feed back to the first diagonal and the blank.
        Q k l ∧ K k l h ∧ L k l o ∧ K h l o ∧
        T a e k ∧ T b e k ∧ T k l h ∧ T h l o ∧ ¬ T k l o ∧
        -- The two reached rows have different dates but identical singleton outputs.
        (∀ z, F (SameRow Q h) z ↔ F (SameRow Q k) z) ∧
        (∀ z, T h h z ↔ T k k z) ∧
        ∃ d, W d ∧ ¬ V d ∧ K h h d ∧ K k k d ∧ T h h d ∧ T k k d
    result ∧ hs_member K L result := by
  obtain ⟨mark,all⟩ := polar_select given
  refine ⟨mark,?_⟩
  intro e ee
  have tables : ∃ K L, rax_solution Q e K L := ⟨_,_,(all e ee).1⟩
  obtain ⟨K,L,sol⟩ := tables
  -- Derive the frame and both graph equations from this single solution.
  obtain ⟨o,f,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,K,L,ra_origin w,sol,?_⟩
  intro F H T V W answers result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  -- Use the same origin, even when the blank row has multiple names.
  have laws := sight_at_origin (sight_views given) ee sol w kc lp
  have copy := laws
  obtain ⟨_,_,_,_,_,_,_,_,dbl,loss⟩ := copy
  obtain ⟨_,_,_,_,d,y,a,b,k,l,_,_,_,_,_,_,star,dy,yd,ne,ab,kl,
    ⟨i,j,h,two,three,prod,cube,hk⟩,_,dk,dl,same,_,_,_,classify,_⟩ := loss
  have ra := dy.1
  have rb := yd.1
  -- Move the two original pairings to the unit column. They retain
  -- every output name, including the same k and l on opposite faces.
  have A := (sight_cell w kc lp).mp (hs_value_cells w kc lp dy (ap_scalar w ra))
  have B := (sight_cell w kc lp).mp (hs_value_cells w kc lp yd (ap_scalar w rb))
  have ak := (A.1 k).mp dk
  have al := (A.2 l).mp dl
  have bk := (B.1 k).mp ((same.1 k).mp dk)
  have bl := (B.2 l).mp ((same.2 l).mp dl)
  have one := (sight_cell w kc lp).mp ⟨⟨k,ak,bk⟩,l,al,bl⟩
  obtain ⟨eh,vh,gap,hh,contact,out,pole,blank,back,test,miss,single,trace,fresh⟩ :=
    thermal_exception_return w ee kc lp two cube hk kl
  obtain ⟨wk,home,emit⟩ := thermal_exception_reach w ee kc lp two cube hk
  -- In the internal count o,e,i,j represent zero, one, two and three.
  -- The same transition sends the seed to V and V to W.
  have first : IntrinsicSum Q o e e := an_swap w ((rc_add_zero w am_refl).mpr am_refl)
  have step : PairedAfter Q e o K L e V :=
    fun _ start next => next o e _ (start o am_refl) first
  have nextStep : PairedAfter Q e o K L i W :=
    fun _ start next => next e i _ (step _ start next) two
  have mate := (thermal_mate_read w ee kc lp).mpr (.inl contact)
  have threshold {m : X} {U : X → Prop} (run : PairedAfter Q e o K L m U) :=
    thermal_stage_threshold w kc lp ee step gap wk mate run
  have noFirst : ¬ answers V l := fun yes => gap ((threshold step).1.mp yes)
  have atSecond : answers W l := (threshold nextStep).1.mpr wk
  refine ⟨laws,fun _ _ _ _ u v => thermal_stage_order w kc lp ee u v,
    fun _ _ run _ action => thermal_stage_symmetry w kc lp ee sol run action,
    a,b,k,l,h,i,j,ra,rb,ne,ab,star,prod,two,three,cube,hk,kl,ak,al,one,?_,eh,
    fun sameH => ne ((thermal_sight_peak w kc lp two three cube ra rb).mpr ⟨one,sameH⟩),
    fun _ _ rx ry => thermal_sight_peak w kc lp two three cube rx ry,
    fun _ _ run => thermal_sight_stage w kc lp two three cube ra rb ne one run,
    step,nextStep,vh,gap,wk,hh,home,emit,⟨a,e,.inr al⟩,mate,
    noFirst,atSecond,fun _ _ run => threshold run,contact,out,pole,blank,
    ⟨home,fun _ ua ue => .inl ⟨a,e,ua,ue,ak⟩⟩,⟨home,fun _ ub ue => .inl ⟨b,e,ub,ue,bk⟩⟩,
    back,test,miss,single,trace,fresh⟩
  intro P
  exact (classify P).trans ⟨fun v => ⟨(dbl P).mp v.1,v.2⟩,fun v => ⟨(dbl P).mpr v.1,v.2⟩⟩

/-- The strict change in the answer to the very same partner reading
    occurs in the closed model. Only this instance uses the model. -/
theorem thermal_sight_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (a b h k l : X),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      let F := PairedOutputs Q e o K L
      let V := F (SameRow Q e)
      let W := F V
      ¬ SameRow Q a b ∧ K a e k ∧ L a e l ∧ SameCell K L a e b e ∧
      K e e h ∧ ¬ SameCell K L a h b h ∧
      V h ∧ ¬ V k ∧ W k ∧ (∀ z, F (SameRow Q h) z ↔ F (SameRow Q k) z) ∧
      K k l h ∧ L k l o ∧
      ¬ (∃ x, V x ∧ LabelMate K L e x l) ∧ ∃ x, W x ∧ LabelMate K L e x l := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,zero,tables,proof,_⟩ := (thermal_sight_from_datum (polar_recover sol ee)).2 e ee
  -- Keep the same witnesses throughout. The first three conjuncts are
  -- the observation laws, order and symmetry, followed by the exception.
  obtain ⟨_,_,_,exception⟩ := proof
  obtain ⟨a,b,k,l,h,_,_,_,_,ne,_,_,_,_,_,_,_,_,reports⟩ := exception
  obtain ⟨ak,al,one,_,eh,split,_,_,stages⟩ := reports
  obtain ⟨_,_,vh,gap,wk,_,_,_,_,_,none,yes,_,feedback⟩ := stages
  obtain ⟨_,back,pole,_,_,_,_,_,_,single,_⟩ := feedback
  exact ⟨X,Q,e,o,K,L,a,b,h,k,l,ee,zero,tables,ne,ak,al,one,eh,split,
    vh,gap,wk,single,back,pole,none,yes⟩

#print axioms thermal_sight_from_datum
#print axioms thermal_sight_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
