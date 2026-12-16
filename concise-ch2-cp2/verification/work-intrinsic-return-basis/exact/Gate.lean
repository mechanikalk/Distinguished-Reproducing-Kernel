noncomputable section
namespace Concise.Front.Lifted
attribute [-instance] Rat.instDenselyNormedField Rat.instNormedField
attribute [local instance 3000] CommRing.toRing Rat.commRing

def conjugate (z : Complex) := Complex.mk z.re (-z.im)
def compactValue (x y : Fin 2 → Complex) : Complex :=
  let h := (1 : Complex) + (x 0 * conjugate (y 0) + x 1 * conjugate (y 1))
  h*h*h

theorem conjugateCheck (z : Complex) : conjugate z = star z := rfl

def moves : Prop := ∃ x y : Fin 2 → Complex, compactValue x y ≠ compactValue y x

theorem collapse (bad : (1:Complex) = 0) (x : Complex) : x=0 :=
  (timesOne x).symm.trans ((congrArg (fun z => x*z) bad).trans (timesZero x))

theorem separates (h : moves) : separatesConstants := by
  obtain ⟨x,y,n⟩ := h
  exact fun bad => n ((collapse bad _).trans (collapse bad _).symm)

def first (a : Complex) : Fin 2 → Complex := fun i => if i.val=0 then a else 0

theorem firstValue (a b : Complex) :
    compactValue (first a) (first b) =
      (1+a*conjugate b)*(1+a*conjugate b)*(1+a*conjugate b) := by
  have v : (0:Complex)*conjugate 0 = 0 :=
    (comm _ _).trans (timesZero _)
  unfold compactValue
  change (1 + (a * conjugate b + 0 * conjugate 0)) *
    (1 + (a * conjugate b + 0 * conjugate 0)) *
    (1 + (a * conjugate b + 0 * conjugate 0)) = _
  rw [v,plusRight]

def phaseUnit := Complex.mk 0 1

theorem conjugateOne : conjugate 1 = 1 := by
  apply components (a:=conjugate 1) (b:=1) rfl
  change -(0:Real)=0
  rw [zero, neg]
  exact eq (fun _ => neg_zero)

theorem paired :
    (compactValue (first phaseUnit) (first 1)).im =
      rep ((1:Sequences)+1) ∧
    (compactValue (first 1) (first phaseUnit)).im =
      rep (-((1:Sequences)+1)) := by
  rw [firstValue,firstValue,conjugateOne,timesOne,comm 1 (conjugate phaseUnit),timesOne]
  have pos : phaseUnit = Complex.mk (rep 0) (rep 1) := components zero Real.ofCauchy_one.symm
  have min : conjugate phaseUnit = Complex.mk (rep 0) (rep (-1)) := by
    apply components zero
    change -(1:Real) = rep (-1)
    exact (congrArg (fun x : Real => -x) Real.ofCauchy_one.symm).trans (neg _)
  rw [min,pos,cOne,sumPair,sumPair,product,product,product,product]
  have clear : (1:Rat) + -1 = 0 := (add_comm _ _).trans (neg_add_cancel _)
  constructor
  · apply eq
    intro n
    change (((1:Rat)+0)*(1+0) + -((0+1)*(0+1))) * (0+1) +
      ((1+0)*(0+1)+(0+1)*(1+0))*(1+0) = 1+1
    rw [add_zero,zero_add,one_mul (1:Rat),clear,zero_mul,zero_add,mul_one]
  apply eq
  intro n
  change (((1:Rat)+0)*(1+0) + -((0+ -1)*(0+ -1))) * (0+ -1) +
    ((1+0)*(0+ -1)+(0+ -1)*(1+0))*(1+0) = -(1+1)
  have mm : (-1:Rat)* -1=1 := by rw [negTimes,one_mul,neg_neg]
  rw [add_zero,zero_add,mm,mul_one,clear,zero_mul,zero_add,one_mul,mul_one,mul_one,negPlus]

theorem movement : moves ↔ separatesConstants := by
  refine ⟨separates,fun sep => ?_⟩
  refine ⟨first phaseUnit,first 1,fun h => ?_⟩
  obtain ⟨p,m⟩ := paired
  have eq := congrArg Real.cauchy (p.symm.trans ((congrArg Complex.im h).trans m))
  have sound : soundSequences := fun {_ _} e => Quot.sound e
  have read : readSequences := (equalityReadback sound).mpr (directComplex.mpr sep)
  have bad := read (a:=((1:Sequences)+1)) (b:=-((1:Sequences)+1)) eq
  obtain ⟨n,tail⟩ := bad 1 (show (0:Rat)<1 from rfl)
  have bound : |((1:Rat)+1) - -(1+1)| < (1 : Rat) := tail n (Nat.le_refl _)
  have nn := le_of_lt (show (0:Rat) < 1 from rfl)
  have small := weak (le_refl (1:Rat)) nn
  have pos := weak nn nn
  rw [add_zero] at small pos
  have four := weak small pos
  rw [add_zero] at four
  rw [sub_eq_add_neg,neg_neg,signMax _ (le_trans nn four)] at bound
  exact not_lt_of_ge four bound

theorem eqEight : moves ↔ residual := by
  apply movement.trans
  exact ⟨fun sep => residualReduction.mpr
    ⟨assignmentConsequence extType,sep,tailConsequence extType⟩,
    fun h => (residualReduction.mp h).2.1⟩

end Concise.Front.Lifted
end
