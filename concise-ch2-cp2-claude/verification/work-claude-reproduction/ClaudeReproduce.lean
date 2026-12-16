import ClaudePlane

/-! Positive reproduction of the cubic kernel on the model plane. Points of the projective plane
are triples; the chart `F × F` sits inside by `up`. A functional built from finitely many point
evaluations with norm weights is a finitely supported positive measure. With a conjugated square
root of minus one such a functional reproduces the kernel. With the identity involution no linear
functional does, even on the chart alone. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Concise.ClaudeModel
open Fld
variable {F : Type} [Fld F]

abbrev P3 (F : Type) := F × F × F

def hh (x y : P3 F) : F := x.1 * y.1† + x.2.1 * y.2.1† + x.2.2 * y.2.2†
def cu (a : F) : F := a * a * a
/-- The cubic kernel in homogeneous coordinates. -/
def kk (x y : P3 F) : F := cu (hh x y)
def up (x : Pt F) : P3 F := (𝟙, x.1, x.2)

def two : F := 𝟙 + 𝟙
def three : F := 𝟙 + 𝟙 + 𝟙
def four : F := two * two
def six : F := two * three
def nine : F := three * three

theorem two_ne : (two : F) ≠ 𝟘 := fun p => by
  have a : (𝟙 : F) * 𝟙† + 𝟙 * 𝟙† = two := by fring [two]
  exact Fld.one_ne_zero (Fld.aniso 𝟙 𝟙 (a.trans p)).1

theorem three_ne : (three : F) ≠ 𝟘 := fun p => by
  obtain ⟨t, ht⟩ := Fld.pyth (𝟙 : F) 𝟙
  have ht' : t * t† = (𝟙 : F) * 𝟙† + 𝟙 * 𝟙† := ht
  have a : t * t† + (𝟙 : F) * 𝟙† = three := by rw [ht']; fring [three]
  exact Fld.one_ne_zero (Fld.aniso t 𝟙 (a.trans p)).2

theorem six_ne : (six : F) ≠ 𝟘 := mul_ne two_ne three_ne

theorem self_conj_inv {n e : F} (hn : n† = n) (he : n * e = 𝟙) : e† = e := by
  have a : n * e† = 𝟙 := by
    have b : (n * e)† = 𝟙 := by rw [he, cj1]
    rw [cjM, hn] at b
    exact b
  have c : e† = n * e * e† := by rw [he, one_mul]
  have d : n * e * e† = e * (n * e†) := by fring
  rw [c, d, a, mul1]

theorem kk_up (x y : Pt F) : kk (up x) (up y) = cu (𝟙 + h x y) := by
  fring [kk, cu, hh, up, h]

/-- The incidence of the plane is the zero set of its kernel. -/
theorem Q_iff_kernel (x y : Pt F) : Q x y ↔ kk (up x) (up y) = 𝟘 := by
  rw [kk_up]
  constructor
  · intro q
    have q' : h x y = -𝟙 := q
    rw [q', addN]
    fring [cu]
  · intro k
    have z : 𝟙 + h x y = 𝟘 := by
      rcases Fld.dec (𝟙 + h x y) 𝟘 with p | p
      · exact p
      · exact absurd k (mul_ne (mul_ne p p) p)
    show h x y = -𝟙
    exact neg_unique z

/-! ### Functionals -/

def fpt (z : P3 F) : (P3 F → F) → F := fun g => g z
def fad (L M : (P3 F → F) → F) : (P3 F → F) → F := fun g => L g + M g
def fsc (c : F) (L : (P3 F → F) → F) : (P3 F → F) → F := fun g => c * c† * L g

/-- Finite combinations of point evaluations with norm weights. -/
inductive PosComb : ((P3 F → F) → F) → Prop
  | point (z : P3 F) : PosComb (fpt z)
  | add {L M : (P3 F → F) → F} : PosComb L → PosComb M → PosComb (fad L M)
  | scale (c : F) {L : (P3 F → F) → F} : PosComb L → PosComb (fsc c L)

structure Linear (L : (P3 F → F) → F) : Prop where
  add : ∀ g g' : P3 F → F, L (fun z => g z + g' z) = L g + L g'
  smul : ∀ (c : F) (g : P3 F → F), L (fun z => c * g z) = c * L g
  ext : ∀ g g' : P3 F → F, (∀ z, g z = g' z) → L g = L g'

theorem PosComb.linear {L : (P3 F → F) → F} (p : PosComb L) : Linear L := by
  induction p with
  | point z => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ e => e z⟩
  | add _ _ a b =>
    refine ⟨fun g g' => ?_, fun c g => ?_, fun g g' e => ?_⟩
    · show _ + _ = _ + _ + (_ + _)
      rw [a.add, b.add]; fring
    · show _ + _ = c * (_ + _)
      rw [a.smul, b.smul]; fring
    · show _ + _ = _ + _
      rw [a.ext g g' e, b.ext g g' e]
  | scale c _ a =>
    refine ⟨fun g g' => ?_, fun d g => ?_, fun g g' e => ?_⟩
    · show c * c† * _ = c * c† * _ + c * c† * _
      rw [a.add]; fring
    · show c * c† * _ = d * (c * c† * _)
      rw [a.smul]; fring
    · show c * c† * _ = c * c† * _
      rw [a.ext g g' e]

/-- Reproduction at every pair of projective points. -/
def Reproduces (L : (P3 F → F) → F) : Prop :=
  ∀ x y : P3 F, L (fun z => kk x z * kk z y) = kk x y

/-- Reproduction at pairs of chart points only. -/
def ChartReproduces (L : (P3 F → F) → F) : Prop :=
  ∀ x y : Pt F, L (fun z => kk (up x) z * kk z (up y)) = kk (up x) (up y)

theorem Reproduces.chart {L : (P3 F → F) → F} (r : Reproduces L) : ChartReproduces L :=
  fun x y => r (up x) (up y)

/-! ### No linear reproduction when the involution is the identity -/

section Real
variable (hid : ∀ a : F, a† = a)
include hid

theorem kA (s t : F) (z : P3 F) : kk (up (s, t)) z = cu (z.1 + s * z.2.1 + t * z.2.2) := by
  have a : hh (up (s, t)) z = 𝟙 * z.1† + s * z.2.1† + t * z.2.2† := rfl
  unfold kk
  rw [a, hid z.1, hid z.2.1, hid z.2.2]
  exact congrArg cu (by fring)

theorem kB (s t : F) (z : P3 F) : kk z (up (s, t)) = cu (z.1 + s * z.2.1 + t * z.2.2) := by
  have a : hh z (up (s, t)) = z.1 * 𝟙† + z.2.1 * s† + z.2.2 * t† := rfl
  unfold kk
  rw [a, hid 𝟙, hid s, hid t]
  exact congrArg cu (by fring)

theorem kV (s t : F) (y : Pt F) : kk (up (s, t)) (up y) = cu (𝟙 + s * y.1 + t * y.2) :=
  kA hid s t (up y)

omit hid

theorem lin4 {L : (P3 F → F) → F} (lin : Linear L) (c1 c2 c3 c4 : F) (g1 g2 g3 g4 : P3 F → F) :
    L (fun z => c1 * g1 z + (c2 * g2 z + (c3 * g3 z + c4 * g4 z))) =
      c1 * L g1 + (c2 * L g2 + (c3 * L g3 + c4 * L g4)) := by
  rw [lin.add (fun z => c1 * g1 z) (fun z => c2 * g2 z + (c3 * g3 z + c4 * g4 z)),
    lin.add (fun z => c2 * g2 z) (fun z => c3 * g3 z + c4 * g4 z),
    lin.add (fun z => c3 * g3 z) (fun z => c4 * g4 z),
    lin.smul, lin.smul, lin.smul, lin.smul]

theorem lin3 {L : (P3 F → F) → F} (lin : Linear L) (c1 c2 c3 : F) (g1 g2 g3 : P3 F → F) :
    L (fun z => c1 * g1 z + (c2 * g2 z + c3 * g3 z)) = c1 * L g1 + (c2 * L g2 + c3 * L g3) := by
  rw [lin.add (fun z => c1 * g1 z) (fun z => c2 * g2 z + c3 * g3 z),
    lin.add (fun z => c2 * g2 z) (fun z => c3 * g3 z), lin.smul, lin.smul, lin.smul]

/-- The mixed difference of the cube keeps only the product of the three entries. -/
theorem mixed (a b c : F) :
    cu (a + 𝟙 * b + 𝟙 * c) + -cu (a + 𝟙 * b + (-𝟙) * c) + -cu (a + (-𝟙) * b + 𝟙 * c) +
      cu (a + (-𝟙) * b + (-𝟙) * c) = four * six * (a * b * c) := by
  fring [cu, four, six, two, three]

/-- The second difference of the cube in the middle entry. -/
theorem second1 (a b c : F) :
    cu (a + 𝟙 * b + 𝟘 * c) + cu (a + (-𝟙) * b + 𝟘 * c) + (-two) * cu (a + 𝟘 * b + 𝟘 * c) =
      six * (a * (b * b)) := by
  fring [cu, six, two, three]

/-- The second difference of the cube in the last entry. -/
theorem second2 (a b c : F) :
    cu (a + 𝟘 * b + 𝟙 * c) + cu (a + 𝟘 * b + (-𝟙) * c) + (-two) * cu (a + 𝟘 * b + 𝟘 * c) =
      six * (a * (c * c)) := by
  fring [cu, six, two, three]

theorem comb4 (a1 a2 a3 a4 : F) :
    𝟙 * a1 + ((-𝟙) * a2 + ((-𝟙) * a3 + 𝟙 * a4)) = a1 + -a2 + -a3 + a4 := by fring
theorem comb4B (a1 a2 a3 a4 B : F) :
    𝟙 * (a1 * B) + ((-𝟙) * (a2 * B) + ((-𝟙) * (a3 * B) + 𝟙 * (a4 * B))) =
      (a1 + -a2 + -a3 + a4) * B := by fring
theorem comb4C (C a1 a2 a3 a4 : F) :
    𝟙 * (C * a1) + ((-𝟙) * (C * a2) + ((-𝟙) * (C * a3) + 𝟙 * (C * a4))) =
      C * (a1 + -a2 + -a3 + a4) := by fring
theorem comb3 (c a1 a2 a3 : F) : 𝟙 * a1 + (𝟙 * a2 + c * a3) = a1 + a2 + c * a3 := by fring
theorem comb3B (c a1 a2 a3 B : F) :
    𝟙 * (a1 * B) + (𝟙 * (a2 * B) + c * (a3 * B)) = (a1 + a2 + c * a3) * B := by fring
theorem comb3C (c C a1 a2 a3 : F) :
    𝟙 * (C * a1) + (𝟙 * (C * a2) + c * (C * a3)) = C * (a1 + a2 + c * a3) := by fring

/-- The mixed difference in the first argument. It isolates `z₀ z₁ z₂`. -/
def Hm (y : Pt F) (z : P3 F) : F :=
  𝟙 * (kk (up (𝟙, 𝟙)) z * kk z (up y)) + ((-𝟙) * (kk (up (𝟙, -𝟙)) z * kk z (up y)) +
    ((-𝟙) * (kk (up (-𝟙, 𝟙)) z * kk z (up y)) + 𝟙 * (kk (up (-𝟙, -𝟙)) z * kk z (up y))))
def Gm (z : P3 F) : F :=
  𝟙 * Hm (𝟙, 𝟙) z + ((-𝟙) * Hm (𝟙, -𝟙) z + ((-𝟙) * Hm (-𝟙, 𝟙) z + 𝟙 * Hm (-𝟙, -𝟙) z))
/-- The second difference in the first argument. It isolates `z₀ z₁²`. -/
def Hs (y : Pt F) (z : P3 F) : F :=
  𝟙 * (kk (up (𝟙, 𝟘)) z * kk z (up y)) + (𝟙 * (kk (up (-𝟙, 𝟘)) z * kk z (up y)) +
    (-two) * (kk (up (𝟘, 𝟘)) z * kk z (up y)))
def Gs (z : P3 F) : F :=
  𝟙 * Hs (𝟘, 𝟙) z + (𝟙 * Hs (𝟘, -𝟙) z + (-two) * Hs (𝟘, 𝟘) z)

include hid

theorem LHm {L : (P3 F → F) → F} (lin : Linear L) (rep : ChartReproduces L) (y : Pt F) :
    L (Hm y) = four * six * (y.1 * y.2) := by
  refine (lin4 lin 𝟙 (-𝟙) (-𝟙) 𝟙 (fun z => kk (up (𝟙, 𝟙)) z * kk z (up y))
    (fun z => kk (up (𝟙, -𝟙)) z * kk z (up y)) (fun z => kk (up (-𝟙, 𝟙)) z * kk z (up y))
    (fun z => kk (up (-𝟙, -𝟙)) z * kk z (up y))).trans ?_
  rw [rep, rep, rep, rep, kV hid, kV hid, kV hid, kV hid, comb4, mixed]
  fring

theorem PHm (y : Pt F) (z : P3 F) :
    Hm y z = four * six * (z.1 * z.2.1 * z.2.2) * kk z (up y) := by
  unfold Hm
  rw [kA hid 𝟙 𝟙 z, kA hid 𝟙 (-𝟙) z, kA hid (-𝟙) 𝟙 z, kA hid (-𝟙) (-𝟙) z, comb4B, mixed]

theorem LGm {L : (P3 F → F) → F} (lin : Linear L) (rep : ChartReproduces L) :
    L Gm = four * (four * six) := by
  refine (lin4 lin 𝟙 (-𝟙) (-𝟙) 𝟙 (Hm (𝟙, 𝟙)) (Hm (𝟙, -𝟙)) (Hm (-𝟙, 𝟙)) (Hm (-𝟙, -𝟙))).trans ?_
  rw [LHm hid lin rep, LHm hid lin rep, LHm hid lin rep, LHm hid lin rep]
  fring [four, two]

theorem PGm (z : P3 F) : Gm z =
    four * six * (z.1 * z.2.1 * z.2.2) * (four * six * (z.1 * z.2.1 * z.2.2)) := by
  unfold Gm
  rw [PHm hid, PHm hid, PHm hid, PHm hid,
    kB hid 𝟙 𝟙 z, kB hid 𝟙 (-𝟙) z, kB hid (-𝟙) 𝟙 z, kB hid (-𝟙) (-𝟙) z, comb4C, mixed]

theorem LHs {L : (P3 F → F) → F} (lin : Linear L) (rep : ChartReproduces L) (y : Pt F) :
    L (Hs y) = six * (y.1 * y.1) := by
  refine (lin3 lin 𝟙 𝟙 (-two) (fun z => kk (up (𝟙, 𝟘)) z * kk z (up y))
    (fun z => kk (up (-𝟙, 𝟘)) z * kk z (up y)) (fun z => kk (up (𝟘, 𝟘)) z * kk z (up y))).trans ?_
  rw [rep, rep, rep, kV hid, kV hid, kV hid, comb3, second1]
  fring

theorem PHs (y : Pt F) (z : P3 F) :
    Hs y z = six * (z.1 * (z.2.1 * z.2.1)) * kk z (up y) := by
  unfold Hs
  rw [kA hid 𝟙 𝟘 z, kA hid (-𝟙) 𝟘 z, kA hid 𝟘 𝟘 z, comb3B, second1]

theorem LGs {L : (P3 F → F) → F} (lin : Linear L) (rep : ChartReproduces L) : L Gs = 𝟘 := by
  refine (lin3 lin 𝟙 𝟙 (-two) (Hs (𝟘, 𝟙)) (Hs (𝟘, -𝟙)) (Hs (𝟘, 𝟘))).trans ?_
  rw [LHs hid lin rep, LHs hid lin rep, LHs hid lin rep]
  fring

theorem PGs (z : P3 F) : Gs z =
    six * (z.1 * (z.2.1 * z.2.1)) * (six * (z.1 * (z.2.2 * z.2.2))) := by
  unfold Gs
  rw [PHs hid, PHs hid, PHs hid, kB hid 𝟘 𝟙 z, kB hid 𝟘 (-𝟙) z, kB hid 𝟘 𝟘 z, comb3C, second2]

/-- The two ways of reading the moment of `z₀² z₁² z₂²` disagree. -/
theorem real_no_reproduction {L : (P3 F → F) → F} (lin : Linear L) : ¬ChartReproduces L := by
  intro rep
  have cmp : L Gm = four * four * L Gs := by
    rw [← lin.smul]
    refine lin.ext _ _ fun z => ?_
    rw [PGm hid, PGs hid]
    fring [four, two]
  rw [LGm hid lin rep, LGs hid lin rep, mul_zero] at cmp
  exact mul_ne (mul_ne two_ne two_ne) (mul_ne (mul_ne two_ne two_ne) six_ne) cmp

/-- In particular no finitely supported positive measure reproduces the kernel. -/
theorem real_no_positive_reproduction : ¬∃ L : (P3 F → F) → F, PosComb L ∧ Reproduces L :=
  fun ⟨_, p, r⟩ => real_no_reproduction hid p.linear r.chart

end Real

#print axioms Q_iff_kernel
#print axioms PosComb.linear
#print axioms real_no_reproduction
#print axioms real_no_positive_reproduction
end Concise.ClaudeModel
