import PolarHomSelection

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PolarHom
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open CycleForms PhaseGrowth
variable {F : Type} [Fld F] {a b c d k t z : F}

/-- A general normalizing factor exists without fixedness. -/
theorem polar_hom_factor (z : F) :
    ∃ a, a*a†*(𝟙+z*z†)=𝟙 := by
  obtain ⟨b,bb⟩ : ∃ b : F, b*b†=𝟙*𝟙†+z*z† := Fld.pyth 𝟙 z
  have nb : b≠𝟘 := by
    intro eq
    rw [eq,zero_mul] at bb
    exact Fld.one_ne_zero (Fld.aniso _ _ bb.symm).1
  rw [cj1,mul1] at bb
  refine ⟨Fld.inv b,?_⟩
  calc
    _ = Fld.inv b * (Fld.inv b)† * (b*b†) := by rw [bb]
    _ = (b*Fld.inv b)*(b*Fld.inv b)† := by fring
    _ = 𝟙 := by rw [mulI nb,cj1,mul1]

/-- If the two active coordinates and the unused one can return
    with separate multipliers, every field admits the exchange. -/
theorem polar_hom_separate (z : F) :
    ∃ (U : P3 F → P3 F) (a b k : F),
      U (𝟙,𝟘,𝟘)=(a,a*z,𝟘) ∧ U (𝟙,z,𝟘)=(b,𝟘,𝟘) ∧
      U (𝟘,𝟘,𝟙)=(𝟘,𝟘,𝟙) ∧
      (∀ x, U (U x)=(k*x.1,k*x.2.1,x.2.2)) ∧
      (∀ x y, hh (U x) (U y)=hh x y) ∧ ∀ x y, kk (U x) (U y)=kk x y := by
  obtain ⟨a,norm⟩ := polar_hom_factor z
  let U := fun x : P3 F =>
    (a*(x.1+z†*x.2.1),a*(z*x.1 + -x.2.1),x.2.2)
  have keep (x y : P3 F) : hh (U x) (U y)=hh x y := by
    calc
      _ = (a*a†*(𝟙+z*z†))*(x.1*y.1† + x.2.1*y.2.1†) + x.2.2*y.2.2† := by
        dsimp only [hh,U]
        fring
      _ = hh x y := by rw [norm,one_mul]; exact rfl
  refine ⟨U,a,a*(𝟙+z*z†),a*a*(𝟙+z*z†),?_,?_,?_,?_,keep,
    fun x y => congrArg cu (keep x y)⟩
  all_goals
    try intro x
    apply Prod.ext
    · dsimp only [U]
      fring
    apply Prod.ext
    · dsimp only [U]
      fring
    exact rfl

/-- For a single nonzero skew d the test at an explicitly determined
    oblique line suffices. There is no need to test all the lines to
    infer a unit skew. -/
theorem polar_hom_one (nd : d≠𝟘) (sk : d†= -d) :
    let r := d*d†
    let b := (r + -𝟙)*Fld.inv (two*r)
    polar_hom_exchange (d*b) ↔ ∃ i : F, i†= -i ∧ i*i= -𝟙 := by
  intro r b
  have nr : r≠𝟘 := mul_ne nd (cj_ne nd)
  have fr : r†=r := by unfold r; fring
  have div : two*r*Fld.inv (two*r)=𝟙 := mulI (mul_ne two_ne nr)
  have fb : b†=b := by
    have fi := self_conj_inv (by rw [cjM,fr]; fring [two]) div
    unfold b
    rw [cjM,cjA,cjN,cj1,fr,fi]
  have step : two*r*b=r + -𝟙 := by
    calc
      _ = (two*r*Fld.inv (two*r))*(r + -𝟙) := by unfold b; fring
      _ = _ := by rw [div,one_mul]
  let u := 𝟙 + -b
  have fu : u†=u := by unfold u; rw [cjA,cj1,cjN,fb]
  have shift : r*(u*u)=𝟙+d*b*(d*b)† := by
    calc
      _ = r + -(two*r*b) + r*(b*b) := by unfold u; fring [two]
      _ = _ := by rw [step,cjM,fb]; unfold r; fring
  refine (polar_hom_exchange_iff _).trans ?_
  rw [←shift]
  constructor
  · rintro ⟨c,fc,eq⟩
    have neg : d*d= -r := by unfold r; rw [sk,mul_neg,neg_neg]
    refine ⟨d*u*c,?_,?_⟩
    · rw [cjM,cjM,sk,fu,fc,neg_mul,neg_mul]
    calc
      _ = c*c*((d*d)*(u*u)) := by fring
      _ = _ := by rw [neg,neg_mul,mul_neg,eq]
  rintro ⟨i,si,ii⟩
  have fp : (i*d*u)† = i*d*u := by rw [cjM,cjM,si,sk,fu]; fring
  have eq : i*d*u*(i*d*u) = r*(u*u) := by
    calc
      _ = (i*i)*(d*d)*(u*u) := by fring
      _ = _ := by rw [ii]; unfold r; rw [sk]; fring
  have np : i*d*u≠𝟘 := by
    intro h
    have no := eq.trans shift
    rw [h,zero_mul] at no
    have bad : 𝟙*𝟙† + d*b*(d*b)†=𝟘 := by rw [cj1,mul1]; exact no.symm
    exact Fld.one_ne_zero (Fld.aniso 𝟙 (d*b) bad).1
  refine ⟨Fld.inv (i*d*u),self_conj_inv fp (mulI np),?_⟩
  calc
    _ = ((i*d*u)*Fld.inv (i*d*u))*((i*d*u)*Fld.inv (i*d*u)) := by rw [←eq]; fring
    _ = _ := by rw [mulI np,mul1]

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes (Entries)

/-- The twisted model exchanges every pair of the prescribed rays.
    One explicit oblique line cannot share the return factor on the
    unused coordinate, despite positive reproduction and expansion. -/
theorem polar_hom_twist :
    ∃ (D : Type) (_ : Fld D),
      let K := Entries (compactPoint (F:=D))
      ReturnsAt K pe pf po ∧ Range.Unique K ∧ Reproducing D ∧ History.Continues K pe pf po ∧
      (∀ z : D, ∃ (U : P3 D → P3 D) (a b k : D),
        U (𝟙,𝟘,𝟘)=(a,a*z,𝟘) ∧ U (𝟙,z,𝟘)=(b,𝟘,𝟘) ∧
        U (𝟘,𝟘,𝟙)=(𝟘,𝟘,𝟙) ∧
        (∀ x, U (U x)=(k*x.1,k*x.2.1,x.2.2)) ∧
        (∀ x y, hh (U x) (U y)=hh x y) ∧ ∀ x y, kk (U x) (U y)=kk x y) ∧
      ∃ d : D, d≠𝟘 ∧ d†= -d ∧
        ¬ polar_hom_exchange (d*((d*d† + -𝟙)*Fld.inv (two*(d*d†)))) := by
  obtain ⟨D,inst,r,_,_,_,_,_,_,_,uniq,rep,cont,_,no⟩ := EventFrame.twist_event
  refine ⟨D,inst,r,uniq,rep,cont,polar_hom_separate,?_⟩
  obtain ⟨A,p,law⟩ := rep
  obtain ⟨z,moved⟩ := Design.moved_scalar (Design.on_projective p) ((Design.chart_iff p).mp law)
  let d := z + -z†
  have sk : d†= -d := by unfold d; fring
  have nd : d≠𝟘 := fun h => moved (neg_inj (neg_unique h))
  refine ⟨d,nd,sk,?_⟩
  intro exchange
  obtain ⟨i,si,ii⟩ := (polar_hom_one nd sk).mp exchange
  exact no ((RankTest.model_centre D).mpr ⟨i,ii,si⟩)

#print axioms polar_hom_factor
#print axioms polar_hom_separate
#print axioms polar_hom_one
#print axioms polar_hom_twist
end Concise.FieldModel.PolarHom
