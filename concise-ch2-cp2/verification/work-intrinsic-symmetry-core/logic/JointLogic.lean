namespace Concise.Extraction
open LogicalStrength Tagged HelperLogic
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Screen
universe u v w
variable {X : Type} {K : X → X → X → Prop} {e f o : X}


/-- Retain only numeric exclusion, nonempty constant products and
    dependent function equality at the indicated levels.
    Every other test is named here. -/
def core : Prop :=
  raw01.{0} ∧ raw01.{u} ∧ raw15.{0} ∧ raw15.{1} ∧ raw15.{u} ∧
  raw23.{0,1} ∧ raw23.{1,1} ∧ raw23.{1,u+1} ∧ raw23.{u+1,1} ∧ raw23.{v,w} ∧
  erase.{1} ∧ erase.{u} ∧ erase.{u+1} ∧ blank ∧
  (tally.{0} ∧ addition.{0}) ∧ (tally.{u} ∧ addition.{u}) ∧
  (true=true) = (¬False) ∧ literals ∧ vacuous.{0} ∧ vacuous.{u} ∧
  zeroCopy.{0} ∧ zeroCopy.{u} ∧ certificate ∧ projective ∧
  liftStable

/-- Pure logical equivalence. Neither direction calls a geometric witness. -/
theorem joint :
    (historical.{u,v,w} ∧ extra) ∧ transport.{u} ↔ core.{u,v,w} := by
  apply Iff.trans (and_congr compress Iff.rfl)
  constructor
  · rintro ⟨⟨l,ex,k,pol,arr,app,_,emp,one,fn,fin,allB,cut,prod,div,cert,tree⟩,cut2,g⟩
    obtain ⟨n,sm,a,b,c,ar,vec,base⟩ := id l
    obtain ⟨arr0,f,cut1,prod0⟩ := id ex
    have tt := boolean_one (two_exact.mp n) sm base b
    have vac0 := (list_exact tt ar a c b pol cut1 f).mp base
    have lit := (polarity_exact n sm a b c ar ex fin vac0 tt).mp pol
    have vac := (list_exact tt ar app one emp pol cut2 g).mp allB
    have d : splitEq.{u} := exact_forces_split vec div
    have d0 : splitEq.{0} := lower_split d
    have z0 : zeroCopy.{0} := (copy_exact d0 n a b c).mp prod0
    have z : zeroCopy.{u} := (copy_exact d k app emp one).mp prod
    have small : erase.{1} := deletion cut1 arr0 (logic23obstruction.mp (function_logical f)) d0
    exact ⟨n,k,arr0,sm,arr,ar,f,vec,g,fn,small,
      deletion cut arr0 (lower g) (splitSort d),
      deletion cut2 arr0 (logic23obstruction.mp (function_logical g)) d,
      blank_rule cut1 sm arr0 small fin f ar (two_exact.mp n),
      (count_exact d0 (two_exact.mp n)).mp ⟨a,b,c⟩,
      (count_exact d (two_exact.mp k)).mp ⟨app,emp,one⟩,tt,lit,vac0,vac,z0,z,cert,tree,from_stable (division_stable (division_logical div))⟩
  rintro ⟨n,k,arr0,sm,arr,ar,f,vec,g,fn,small,del,big,blank',zero,large,
    tt,lit,vac0,vac,z0,z,cert,tree,stable⟩
  have em := excluded (lift_of_constant sm) stable
  have n9 : nine.{u} := (nine_iff (lift_of_constant sm)).mpr
    ⟨logic23obstruction.mp (function_logical vec),em⟩
  have d : splitEq.{u} := (nine_exact.mp n9).2
  have d0 : splitEq.{0} := lower_split d
  have neg : negativeEquality.{0} := two_exact.mp n
  have ext : pointwise.{1,1} := logic23obstruction.mp (function_logical f)
  have fin : raw24 := finite small arr0 ext d0 neg ar vac0
  obtain ⟨a,b,c⟩ := (count_exact d0 neg).mpr zero
  obtain ⟨app,emp,one⟩ := (count_exact d (two_exact.mp k)).mpr large
  have cut1 : raw27.{1} := extraction d0 blank' arr0 ar neg fin sm f small small ext
  have cut : raw27.{u} := extraction d0 blank' arr0 ar neg fin sm f small del (lower g)
  have cut2 : raw27.{u+1} := extraction d0 blank' arr0 ar neg fin sm f small big
    (logic23obstruction.mp (function_logical g))
  have ex : extra := ⟨arr0,f,cut1,(copy_exact d0 n a b c).mpr z0⟩
  have pol : raw13 := (polarity_exact n sm a b c ar ex fin vac0 tt).mpr lit
  have l : instances.{u} := ⟨n,sm,a,b,c,ar,vec,(list_exact tt ar a c b pol cut1 f).mpr vac0⟩
  have prod : raw31.{u} := (copy_exact d k app emp one).mpr z
  exact ⟨⟨l,ex,k,pol,arr,app,demorgan l ex fin (fun P => em (¬P)),
    emp,one,fn,fin,(list_exact tt ar app one emp pol cut2 g).mpr vac,cut,prod,
    (division_relative vec k prod).mpr d,cert,tree⟩,cut2,g⟩

theorem relative (whole : WholeComparison K) :
    retained.{u,v,w} K ↔ core.{u,v,w} :=
  (reduction whole).symm.trans joint

theorem profile_cost (data : historical.{u,v,w}) :
    propEquality ↔ ((∀ P : Prop, P → P=True) ∧ (∀ P : Prop, (¬P) → P=False)) := by
  constructor
  · intro pe
    exact ⟨fun P p => pe _ _ ⟨fun _ => True.intro,fun _ => p⟩,
      fun P np => pe _ _ ⟨np,False.elim⟩⟩
  rintro ⟨pos,neg⟩ P Q eq
  rcases historical_em data P with p|p
  · exact (pos _ p).trans (pos _ (eq.mp p)).symm
  exact (neg _ p).trans (neg _ (fun q => p (eq.mpr q))).symm

end Concise.Extraction
