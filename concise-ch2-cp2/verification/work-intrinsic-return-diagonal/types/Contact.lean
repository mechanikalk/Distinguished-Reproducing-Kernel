namespace Concise.Front.Scope
open Drk.Logicality.NativeArithmetic ConstructiveScope
attribute [-instance] Rat.instDenselyNormedField Rat.instNormedField
attribute [local instance 3000] CommRing.toRing Rat.commRing

/-- A late first hit has a small, strictly positive amplitude. -/
def amplitude (n : Nat) : Rat :=
  ⟨1,n+1,Nat.succ_ne_zero _,copFlip (unitGcd _)⟩

theorem amplitudePos (n : Nat) : 0 < amplitude n := by
  apply (lessCross _ _).mpr
  change (0:Int)*↑(n+1) < 1*1
  rw [zeroProduct]
  exact ltWitness.mpr ⟨1,Nat.succ_pos _,rfl⟩

theorem amplitudeSmall {n : Nat} {ε : Rat} (p : 0 < ε) (le : ε.den ≤ n) :
    amplitude n < ε := by
  have h : (0:Int)*↑ε.den < ε.num*1 := (lessCross 0 ε).mp p
  rw [zeroProduct,rightUnit] at h
  have one : (1:Int) ≤ ε.num := by
    obtain ⟨k,t,e⟩ := ltWitness.mp h
    rw [shiftZero] at e
    obtain ⟨j,f⟩ := extend (show 1 ≤ k from t)
    exact leWitness.mpr ⟨j,e.trans (congrArg Int.ofNat f)⟩
  have g := (weighted (Nat.succ_pos n)).mpr one
  apply (lessCross _ _).mpr
  apply strictChain _ g
  change (1:Int)*↑ε.den < 1*↑(n+1)
  rw [Int.one_mul,Int.one_mul]
  obtain ⟨j,e⟩ := extend le
  exact ltWitness.mpr ⟨j+1,Nat.succ_pos j,congrArg Int.ofNat (congrArg Nat.succ e)⟩

def firstAt {b : Nat → Bool} {n : Nat} (h : scFin_any n b = true) : Nat :=
  (scOne_least b (by
    obtain ⟨m,_,yes⟩ := (scFin_some _ _).mp h
    exact ⟨m,yes⟩)).val

def signal (b : Nat → Bool) (n : Nat) : Rat :=
  if h : scFin_any n b = true then amplitude (firstAt h) else 0

theorem signalAfter {b : Nat → Bool} {n : Nat} (h : scFin_any n b = true)
    {k : Nat} (nk : n ≤ k) : signal b k = amplitude (firstAt h) := by
  obtain ⟨j,jk,yes⟩ := (scFin_some _ _).mp h
  have hit := (scFin_some k b).mpr ⟨j,Nat.le_trans jk nk,yes⟩
  exact dif_pos hit

theorem signalCauchy (b : Nat → Bool) : IsCauSeq abs (signal b) := by
  intro ε p
  refine ⟨ε.den,fun n le => ?_⟩
  by_cases a : scFin_any ε.den b = true
  · rw [signalAfter a le,signalAfter a (Nat.le_refl _),sub_self,IsAbsoluteValue.abv_zero abs]
    exact p
  have z : signal b ε.den = 0 := dif_neg a
  rw [z,sub_eq_add_neg,neg_zero,add_zero]
  by_cases h : scFin_any n b = true
  · have yes : b (firstAt h) = true := (scOne_least b (by
      obtain ⟨m,_,yes⟩ := (scFin_some _ _).mp h
      exact ⟨m,yes⟩)).property.1
    have gt : ε.den < firstAt h := Nat.lt_of_not_ge fun low =>
      a ((scFin_some _ _).mpr ⟨_,low,yes⟩)
    rw [signalAfter h (Nat.le_refl _),signMax _ (le_of_lt (amplitudePos _))]
    exact amplitudeSmall p (Nat.le_of_lt gt)
  rw [show signal b n = 0 from dif_neg h,IsAbsoluteValue.abv_zero abs]
  exact p

def row (b : Nat → Bool) : Sequences := ⟨signal b,signalCauchy b⟩

/-- The real axis zero equation in the compact affine chart. -/
def compactHit (a y : Sequences) : Prop := 1 + a*y ≈ 0

theorem hitAt {b : Nat → Bool} {n : Nat} (h : scFin_any n b = true) :
    compactHit (row b) (CauSeq.const abs (-(amplitude (firstAt h))⁻¹)) := by
  apply eventual _ _ n
  intro k le
  change 1 + signal b k * (-(amplitude (firstAt h))⁻¹) = 0
  rw [signalAfter h le,mul_neg,Field.mul_inv_cancel _ (ne_of_gt (amplitudePos _)),add_neg_cancel]

theorem hitRead {b : Nat → Bool} {y : Sequences} (c : compactHit (row b) y) :
    ∃ n, b n = true := by
  obtain ⟨k,h⟩ := (vanishIff.mp c) 1 (show (0:Rat)<1 from rfl)
  have t : |1 + signal b k * y k| < 1 := h k (Nat.le_refl _)
  by_cases found : scFin_any k b = true
  · obtain ⟨j,_,p⟩ := (scFin_some _ _).mp found
    exact ⟨j,p⟩
  rw [show signal b k = 0 from dif_neg found,zero_mul,add_zero,
    signMax _ (le_of_lt (show (0:Rat)<1 from rfl))] at t
  exact (not_lt_of_ge (le_refl _) t).elim

theorem hitIff (b : Nat → Bool) :
    (∃ y, compactHit (row b) y) ↔ ∃ n, b n = true := by
  refine ⟨fun ⟨_,h⟩ => hitRead h,?_⟩
  rintro ⟨n,h⟩
  exact ⟨_,hitAt ((scFin_some n b).mpr ⟨n,Nat.le_refl _,h⟩)⟩

theorem rowZero (b : Nat → Bool) :
    row b ≈ 0 ↔ ¬ ∃ n, b n = true := by
  constructor
  · rintro zero ⟨n,p⟩
    have found := (scFin_some n b).mpr ⟨n,Nat.le_refl _,p⟩
    obtain ⟨k,h⟩ := (vanishIff.mp zero) _ (amplitudePos (firstAt found))
    have t : |signal b (k+n)| < amplitude (firstAt found) := h _ (Nat.le_add_right _ _)
    rw [signalAfter found (Nat.le_add_left _ _),signMax _ (le_of_lt (amplitudePos _))] at t
    exact (not_lt_of_ge (le_refl _) t)
  intro miss
  apply eventual _ _ 0
  intro n _
  apply dif_neg
  intro found
  obtain ⟨j,_,p⟩ := (scFin_some _ _).mp found
  exact miss ⟨j,p⟩

/-- A true supported closed formula gives a nonvanishing row. -/
theorem active (φ : NFormula) (hc : formulaClosed φ = true) (hs : ConstructiveScope.traceSupported φ = true)
    (ρ : Nat → Nat) (ht : numberFormula ρ φ) : ¬ row (scOne_bit φ) ≈ 0 := by
  intro zero
  exact scOne_nonnull φ hc hs ρ ht fun x e => (rowZero _).mp zero ((scOne_point _).mp ⟨x,e⟩)

def onRows : Prop := ∀ φ, formulaClosed φ = true → ConstructiveScope.traceSupported φ = true →
  ¬ row (scOne_bit φ) ≈ 0 → ∃ y, compactHit (row (scOne_bit φ)) y

theorem contactExact : scOne_return ↔ onRows := by
  constructor
  · intro fixed φ hc hs live
    apply (hitIff _).mpr
    apply (scOne_point _).mp
    apply fixed φ hc hs
    exact fun all => live ((rowZero _).mpr fun yes =>
      let ⟨x,e⟩ := (scOne_point _).mpr yes
      all x e)
  intro complete φ hc hs T nonnull
  apply (scOne_point _).mpr
  apply (hitIff _).mp
  apply complete φ hc hs
  exact fun zero => nonnull fun x e => (rowZero _).mp zero ((scOne_point _).mp ⟨x,e⟩)

theorem unrestricted :
    (∀ b, ¬ row b ≈ 0 → ∃ y, compactHit (row b) y) ↔
      ∀ b : Nat → Bool, (¬¬ ∃ n, b n = true) → ∃ n, b n = true :=
  ⟨fun all b nn => (hitIff b).mp (all b (fun zero => nn ((rowZero b).mp zero))),
    fun mp b live => (hitIff b).mpr (mp b (fun miss => live ((rowZero b).mpr miss)))⟩

/-- The row, if it has a partner, has a single partner up to
    equivalence of representatives. Its value codes the first hit. -/
def partner (j : Nat) : Sequences := CauSeq.const abs (-(amplitude j)⁻¹)

theorem canonicalHit {b : Nat → Bool} {n : Nat} (h : scFin_any n b = true)
    {y : Sequences} (eq : compactHit (row b) y) : y ≈ partner (firstAt h) := by
  let d := (amplitude (firstAt h))⁻¹
  let c := CauSeq.const abs d
  have factor : y ≈ c * (1 + row b * y) + -c := by
    apply eventual _ _ n
    intro k le
    change y k = d * (1 + signal b k * y k) + -d
    have mul : d * amplitude (firstAt h) = 1 :=
      (mul_comm _ _).trans (Field.mul_inv_cancel _ (ne_of_gt (amplitudePos _)))
    rw [signalAfter h le,mul_add,mul_one,← mul_assoc,mul,one_mul,add_comm d,add_assoc,
      add_neg_cancel,add_zero]
  refine Setoid.trans factor (Setoid.trans
    (CauSeq.add_equiv_add (CauSeq.mul_equiv_mul (Setoid.refl c) eq) (Setoid.refl (-c))) ?_)
  apply eventual _ _ 0
  intro k _
  change d * 0 + -d = -d
  rw [mul_zero,zero_add]

theorem readFirst (b : Nat → Bool) (y : Sequences) :
    compactHit (row b) y ↔
      ∃ n, scOne_first (fun j => b j = true) n ∧ y ≈ partner n := by
  constructor
  · intro h
    obtain ⟨k,yes⟩ := hitRead h
    have bound := (scFin_some k b).mpr ⟨k,Nat.le_refl _,yes⟩
    exact ⟨firstAt bound,(scOne_least b ⟨k,yes⟩).property,canonicalHit bound h⟩
  rintro ⟨m,first,v⟩
  have bound := (scFin_some m b).mpr ⟨m,Nat.le_refl _,first.1⟩
  have e : m = firstAt bound := scOne_only first (scOne_least b ⟨m,first.1⟩).property
  rw [e] at v
  exact Setoid.trans (CauSeq.add_equiv_add (Setoid.refl (1:Sequences))
      (CauSeq.mul_equiv_mul (Setoid.refl (row b)) v)) (hitAt bound)

theorem hitUnique {b : Nat → Bool} {x y : Sequences}
    (hx : compactHit (row b) x) (hy : compactHit (row b) y) : x ≈ y := by
  obtain ⟨m,u,p⟩ := (readFirst b x).mp hx
  obtain ⟨n,v,q⟩ := (readFirst b y).mp hy
  rw [scOne_only u v] at p
  exact Setoid.trans p (Setoid.symm q)

/-- Reading any contact yields the canonical decoded proof, as data. -/
def fromContact (φ : NFormula) (y : Sequences) (h : compactHit (row (scOne_bit φ)) y) :
    scOne_output φ := scOne_run φ ((scClean_code φ).mpr (hitRead h))

theorem exactOutput (φ : NFormula) (y : Sequences) :
    compactHit (row (scOne_bit φ)) y ↔ ∃ out : scOne_output φ, y ≈ partner out.val.1 := by
  refine (readFirst _ _).trans ?_
  constructor
  · rintro ⟨m,p,eq⟩
    let q := scOne_decode φ m p.1
    exact ⟨⟨(m,q.val),p,q.property⟩,eq⟩
  exact fun ⟨out,eq⟩ => ⟨out.val.1,out.property.1,eq⟩

/-- Guarded formulas reach an actual partner, with no search premise. -/
theorem guardedContact (φ : NFormula) (hc : formulaClosed φ = true)
    (hw : scFin_Wide φ) (ρ : Nat → Nat) (ht : numberFormula ρ φ) :
    ∃ y, compactHit (row (scOne_bit φ)) y :=
  let out := scOne_guarded φ hc hw ρ ht
  ⟨_,(exactOutput φ _).mpr ⟨out,Setoid.refl _⟩⟩

/-- The displayed rate is an inequality on the existing sequence.
    No selection of convergence witnesses is used. -/
def fast (a : Sequences) : Prop := ∀ n k : Nat, n ≤ k → |a k - a n| < amplitude n

theorem rowFast (b : Nat → Bool) : fast (row b) := by
  intro n k le
  change |signal b k - signal b n| < amplitude n
  by_cases a : scFin_any n b = true
  · rw [signalAfter a le,signalAfter a (Nat.le_refl _),sub_self,IsAbsoluteValue.abv_zero abs]
    exact amplitudePos _
  rw [show signal b n = 0 from dif_neg a,sub_eq_add_neg,neg_zero,add_zero]
  by_cases h : scFin_any k b = true
  · have yes : b (firstAt h) = true := (scOne_least b (by
      obtain ⟨m,_,yes⟩ := (scFin_some _ _).mp h
      exact ⟨m,yes⟩)).property.1
    have gt : n < firstAt h := Nat.lt_of_not_ge fun low =>
      a ((scFin_some _ _).mpr ⟨_,low,yes⟩)
    rw [signalAfter h (Nat.le_refl _),signMax _ (le_of_lt (amplitudePos _))]
    exact amplitudeSmall (amplitudePos n) gt
  rw [show signal b k = 0 from dif_neg h,IsAbsoluteValue.abv_zero abs]
  exact amplitudePos _

theorem detected {a : Sequences} (f : fast a) {n : Nat} (hit : amplitude n < |a n|) :
    ∃ y, compactHit a y := by
  let δ := |a n| - amplitude n
  have p : 0 < δ := by
    apply lt_of_not_ge
    intro h
    have t := (stableShift _ _ (amplitude n)).mpr h
    unfold δ at t
    rw [sub_add_cancel,zero_add] at t
    exact not_lt_of_ge t hit
  have bound (k : Nat) (le : n ≤ k) : δ ≤ |a k| := by
    have t := IsAbsoluteValue.abv_add abs (a n-a k) (a k)
    rw [sub_add_cancel,symmetric abs (a n) (a k)] at t
    have u := le_trans t (weak (le_of_lt (f n k le)) (le_refl _))
    apply (stableShift δ _ (amplitude n)).mp
    unfold δ
    rw [sub_add_cancel,add_comm _ (amplitude n)]
    exact u
  let t : Sequences := ⟨_,reciprocalCauchy abs p (a:=a) bound⟩
  refine ⟨-t,eventual _ _ n ?_⟩
  intro k le
  change 1 + a k * -(a k)⁻¹ = 0
  rw [mul_neg,Field.mul_inv_cancel _ (aboveMin abs p (bound k le)),add_neg_cancel]

theorem silent {a : Sequences} (miss : ∀ n, ¬ amplitude n < |a n|) : a ≈ 0 := by
  apply vanishIff.mpr
  intro ε p
  exact ⟨ε.den,fun n le => lt_of_le_of_lt (le_of_not_gt (miss n)) (amplitudeSmall p le)⟩

theorem allFast :
    (∀ a, fast a → ¬ a ≈ 0 → ∃ y, compactHit a y) ↔
      ∀ b : Nat → Bool, (¬¬ ∃ n, b n = true) → ∃ n, b n = true := by
  refine ⟨fun h => unrestricted.mp fun b => h (row b) (rowFast b),?_⟩
  intro mp a f live
  let b := fun n => decide (amplitude n < |a n|)
  obtain ⟨n,yes⟩ := mp b fun miss =>
    live (silent fun n h => miss ⟨n,decide_eq_true h⟩)
  exact detected f (n:=n) (of_decide_eq_true yes)

theorem partnerInjective {m n : Nat} (h : partner m ≈ partner n) : m = n := by
  have eq : -(amplitude m)⁻¹ = -(amplitude n)⁻¹ := (CauSeq.const_equiv).mp h
  have z := congrArg Neg.neg eq
  rw [neg_neg,neg_neg] at z
  have step : amplitude m = amplitude n := by
    calc
      amplitude m = amplitude m * 1 := (mul_one _).symm
      _ = amplitude m * (amplitude n * (amplitude n)⁻¹) := congrArg (amplitude m * ·)
        (Field.mul_inv_cancel _ (ne_of_gt (amplitudePos n))).symm
      _ = amplitude n := by
        rw [← z,mul_comm (amplitude n),← mul_assoc,
          Field.mul_inv_cancel _ (ne_of_gt (amplitudePos m)),one_mul]
  exact Nat.succ.inj (congrArg Rat.den step)

theorem hitCode (b : Nat → Bool) (n : Nat) :
    compactHit (row b) (partner n) ↔ scOne_first (fun j => b j=true) n := by
  refine (readFirst _ _).trans ?_
  constructor
  · rintro ⟨j,f,k⟩
    exact (partnerInjective k).symm ▸ f
  exact fun f => ⟨n,f,Setoid.refl _⟩

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times Numeral)
open Concise.NativeIncidenceDiagram.PencilMoves (zero_axis product_axis)
open Growth Release Temperature

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a x : X}

/-- In a returning chart the inverse of a fixed nonzero scalar
    has the opposite of that scalar as its only axial contact. -/
theorem reciprocalContact (p : Spine Q e f o) (anc : Anchor Q e)
    (sq : SquareValue Q e f a) (inv : Times Q e f x a e) :
    ∃ t, Radial Q e t ∧ Plus Q e f x t o ∧ ∀ y, Radial Q e y → (Q y a ↔ y=t) := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨t,opp⟩ := op.solve p.origin (product_axes inv).1 (zero_axis p.origin)
  have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr opp).2.1
  have ad := norm_square_fixed p sq
  obtain ⟨u,ta⟩ := p.product rt ad.1
  have neg := p.right_dist opp inv ta (p.times_zero_left ad.1)
  have hit : Q t a := (pair_hit p (line_pair p rt ad ta)).mpr
    ((anchor_edge p.incidence p.moves anc (product_axis ta)).mpr ⟨o,p.origin,neg⟩)
  refine ⟨t,rt,opp,fun y ry => ⟨fun h => ?_,fun e => e.symm ▸ hit⟩⟩
  exact (p.incidence.concurrent (p.reverse rt hit) (p.reverse ry h)
    ((p.pencil rt (fun z => z _ hit) y).mpr ry)).symm

/-- The negative integer labels giving contact with this Cauchy row.
    Both integer labels and additive opposites use chart arithmetic. -/
def mask (Q : X → X → Prop) (e f o : X) (b : Nat → Bool) (y : X) : Prop :=
  ∃ n x, Numeral Q e f (n+1) x ∧ Plus Q e f x y o ∧ compactHit (row b) (partner n)

def representedRow (Q : X → X → Prop) (e f o : X) (b : Nat → Bool) : Prop :=
  ∃ a, SquareValue Q e f a ∧ ∀ y, Radial Q e y → (Q y a ↔ mask Q e f o b y)

theorem realizeHit (r : ReturnsAt K e f o) (b : Nat → Bool) (found : ∃ n, b n=true) :
    representedRow (Links K) e f o b := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨j,first⟩ := scOne_least b found
  obtain ⟨x,a,num,inv,sq,_⟩ := History.inverse_mark p anc ab j
  obtain ⟨t,_,opp,hit⟩ := reciprocalContact p anc sq inv
  refine ⟨a,sq,fun y ry => (hit y ry).trans ?_⟩
  constructor
  · rintro rfl
    exact ⟨j,x,num,opp,(hitCode _ _).mpr first⟩
  rintro ⟨n,u,index,other,c⟩
  obtain rfl := scOne_only first ((hitCode b n).mp c)
  obtain ⟨v,_,_,only⟩ := index_value p (j+1)
  have k := (only _ index).trans (only _ num).symm
  subst u
  exact (Seed.moves p.incidence p.moves).cancel p.origin other opp

theorem realizeIff (r : ReturnsAt K e f o) (b : Nat → Bool) :
    representedRow (Links K) e f o b ↔ (¬ ∃ n, b n=true) ∨ ∃ n, b n=true := by
  obtain ⟨p,anc,_⟩ := geometry r
  constructor
  · rintro ⟨a,sq,read⟩
    have ra := (norm_square_fixed p sq).1
    rcases p.split ra with zero|live
    · left
      intro found
      obtain ⟨j,first⟩ := scOne_least b found
      obtain ⟨x,num,mk,_⟩ := index_value p (j+1)
      obtain ⟨t,op⟩ := (Seed.moves p.incidence p.moves).solve p.origin mk.radial (zero_axis p.origin)
      have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr op).2.1
      exact zero t (p.reverse rt ((read t rt).mpr ⟨j,x,num,op,(hitCode _ _).mpr first⟩))
    obtain ⟨x,_,_,_,xa,_⟩ := p.two_sided_inverse ra live
    obtain ⟨t,rt,_,ht⟩ := reciprocalContact p anc sq xa
    obtain ⟨_,_,_,_,hit⟩ := (read t rt).mp ((ht t rt).mpr rfl)
    exact .inr (hitRead hit)
  rintro (miss|found)
  · refine ⟨o,⟨o,o,adjoint_zero p,p.times_zero_left (zero_axis p.origin)⟩,fun y ry => ?_⟩
    exact ⟨fun h => (p.origin y (p.reverse ry h)).elim,
      fun ⟨_,_,_,_,hit⟩ => (miss (hitRead hit)).elim⟩
  exact realizeHit r b found

/-- For a nonvanishing row, representation by an actual chart point
    recovers an output, with no choice of a sequence of proof codes. -/
theorem chartOutput (r : ReturnsAt K e f o) (b : Nat → Bool) (live : ¬ row b ≈ 0) :
    representedRow (Links K) e f o b ↔ ∃ y, compactHit (row b) y := by
  refine (realizeIff r b).trans (Iff.trans ?_ (hitIff b).symm)
  exact ⟨fun h => h.resolve_left (fun miss => live ((rowZero b).mpr miss)),Or.inr⟩

def chartSearch (Q : X → X → Prop) (e f o : X) : Prop :=
  ∀ φ, formulaClosed φ = true → ConstructiveScope.traceSupported φ = true →
    ¬ row (scOne_bit φ) ≈ 0 → representedRow Q e f o (scOne_bit φ)

theorem chartExact (r : ReturnsAt K e f o) :
    scOne_return ↔ chartSearch (Links K) e f o := by
  refine contactExact.trans ?_
  exact ⟨fun h φ hc hs live => (chartOutput r _ live).mpr (h φ hc hs live),
    fun h φ hc hs live => (chartOutput r _ live).mp (h φ hc hs live)⟩

theorem chartAll (r : ReturnsAt K e f o) :
    (∀ b, representedRow (Links K) e f o b) ↔
      ∀ b : Nat → Bool, (¬ ∃ n, b n=true) ∨ ∃ n, b n=true :=
  ⟨fun h b => (realizeIff r b).mp (h b),fun h b => (realizeIff r b).mpr (h b)⟩

theorem chartCanonical (r : ReturnsAt K e f o) (φ : NFormula)
    (hc : formulaClosed φ = true) (hs : ConstructiveScope.traceSupported φ = true)
    (ρ : Nat → Nat) (ht : numberFormula ρ φ) :
    representedRow (Links K) e f o (scOne_bit φ) ↔ Nonempty (scOne_output φ) := by
  refine (chartOutput r _ (active φ hc hs ρ ht)).trans ?_
  exact ⟨fun ⟨y,h⟩ => ⟨fromContact φ y h⟩,
    fun ⟨v⟩ => ⟨_,(exactOutput φ _).mpr ⟨v,Setoid.refl _⟩⟩⟩

/-- There is at most one point representing the entire axial pattern,
    whether or not the stream is known to accept. -/
theorem imageUnique (r : ReturnsAt K e f o) (b : Nat → Bool)
    {u v : X} (su : SquareValue (Links K) e f u) (sv : SquareValue (Links K) e f v)
    (hu : ∀ y, Radial (Links K) e y → (Links K y u ↔ mask (Links K) e f o b y))
    (hv : ∀ y, Radial (Links K) e y → (Links K y v ↔ mask (Links K) e f o b y)) :
    u = v := by
  have p := r.spine
  refine p.axis_unique (norm_square_fixed p su).1 (norm_square_fixed p sv).1 ?_
  intro y ry
  exact ⟨fun h => p.symmetric ((hv y ry).mpr ((hu y ry).mp (p.symmetric h))),
    fun h => p.symmetric ((hu y ry).mpr ((hv y ry).mp (p.symmetric h)))⟩

/-- Non-nullity of the representation problem follows before
    assuming either search or row representation. -/
theorem imageNonnull (r : ReturnsAt K e f o) (φ : NFormula)
    (hc : formulaClosed φ = true) (hs : ConstructiveScope.traceSupported φ = true)
    (ρ : Nat → Nat) (ht : numberFormula ρ φ) :
    ¬¬ representedRow (Links K) e f o (scOne_bit φ) :=
  fun no => active φ hc hs ρ ht ((rowZero _).mpr (fun found =>
    no (realizeHit r _ found)))

end Concise.Front.Scope
