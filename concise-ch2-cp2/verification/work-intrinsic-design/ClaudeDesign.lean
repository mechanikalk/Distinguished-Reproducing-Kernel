import ClaudeReproduce
import ClaudeRing

/-! A finitely supported positive measure reproducing the cubic kernel. The 31 nodes have entries
in `0, ±1, ±j` with `j² = -1` and `conj j = -j`. Three have one nonzero entry, twelve have two and
sixteen have three; their weights are `1/2`, `1/24` and `1/96`. Averaging over the four phases of
an entry removes every monomial in which that entry and its conjugate occur to different degrees.
What is left is a positive cubature for the cubic moments of the triangle. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Concise.ClaudeModel
open Fld RingFast
variable {F : Type} [Fld F]

/-! ### Phase sums -/

theorem aux3 (A B u v U V : F) (h1 : U * U = -(u * u)) (h2 : V * V = -(v * v))
    (h3 : U * V = -(u * v)) :
    cu (A + -U) * cu (B + V) + cu (A + U) * cu (B + -V) =
      two * (cu A * cu B + (-(three * (cu A * B * (v * v))) + (-(three * (A * cu B * (u * u))) +
        (nine * (A * B * (u * u * (v * v))) + (nine * (A * A * (B * B) * (u * v)) +
        (-(three * (A * A * (u * (v * v * v)))) + (-(three * (B * B * (u * u * u * v))) +
        cu u * cu v))))))) := by
  have e : cu (A + -U) * cu (B + V) + cu (A + U) * cu (B + -V) =
      two * (cu A * cu B + (three * (cu A * B) * (V * V) + (three * (A * cu B) * (U * U) +
        (nine * (A * B) * ((U * U) * (V * V)) + (-(nine * (A * A * (B * B)) * (U * V)) +
        (-(three * (A * A) * ((U * V) * (V * V))) + (-(three * (B * B) * ((U * U) * (U * V))) +
        -((U * V) * ((U * V) * (U * V)))))))))) := by
    xring [cu, two, three, nine]
  rw [e, h1, h2, h3]
  xring [cu, two, three, nine]

theorem aux2 (A B u v U V : F) (h1 : U * U = -(u * u)) (h2 : V * V = -(v * v))
    (h3 : U * V = -(u * v)) :
    (A + -U) * (A + -U) * ((B + V) * (B + V)) + (A + U) * (A + U) * ((B + -V) * (B + -V)) =
      two * (A * A * (B * B) + (-(A * A * (v * v)) + (-(B * B * (u * u)) +
        (u * u * (v * v) + four * (A * B * (u * v)))))) := by
  have e : (A + -U) * (A + -U) * ((B + V) * (B + V)) +
      (A + U) * (A + U) * ((B + -V) * (B + -V)) =
      two * (A * A * (B * B) + (A * A * (V * V) + (B * B * (U * U) +
        ((U * U) * (V * V) + -(four * (A * B) * (U * V)))))) := by
    xring [two, four]
  rw [e, h1, h2, h3]
  xring [two, four]

theorem aux1 (A B u v U V : F) (h3 : U * V = -(u * v)) :
    (A + -U) * (B + V) + (A + U) * (B + -V) = two * (A * B + u * v) := by
  have e : (A + -U) * (B + V) + (A + U) * (B + -V) = two * (A * B + -(U * V)) := by xring [two]
  rw [e, h3]
  xring [two]

section Phase
variable {j : F} (hj : j * j = -𝟙)
include hj

theorem jj (u v : F) : j * u * (j * v) = -(u * v) := by
  have a : j * u * (j * v) = j * j * (u * v) := by xring
  rw [a, hj]; xring

/-- Cubic phase sum over `1, -1, j, -j`, with `jb` standing for the conjugate of `j`. -/
theorem ph3 {jb : F} (hb : jb = -j) (A B u v : F) :
    cu (A + 𝟙 * u) * cu (B + 𝟙 * v) + (cu (A + (-𝟙) * u) * cu (B + (-𝟙) * v) +
      (cu (A + jb * u) * cu (B + j * v) + cu (A + (-jb) * u) * cu (B + (-j) * v))) =
      four * (cu A * cu B + (nine * (A * A * (B * B) * (u * v)) +
        (nine * (A * B * (u * u * (v * v))) + cu u * cu v))) := by
  subst hb
  have hX := aux3 A B u v (j * u) (j * v) (jj hj u u) (jj hj v v) (jj hj u v)
  have s : cu (A + 𝟙 * u) * cu (B + 𝟙 * v) + (cu (A + (-𝟙) * u) * cu (B + (-𝟙) * v) +
      (cu (A + (-j) * u) * cu (B + j * v) + cu (A + (- -j) * u) * cu (B + (-j) * v))) =
      cu (A + u) * cu (B + v) + cu (A + -u) * cu (B + -v) +
        (cu (A + -(j * u)) * cu (B + j * v) + cu (A + j * u) * cu (B + -(j * v))) := by
    xring [cu]
  refine (s.trans (congrArg (fun t => cu (A + u) * cu (B + v) + cu (A + -u) * cu (B + -v) + t)
    hX)).trans ?_
  xring [cu, two, three, four, nine]

theorem ph2 {jb : F} (hb : jb = -j) (A B u v : F) :
    (A + 𝟙 * u) * (A + 𝟙 * u) * ((B + 𝟙 * v) * (B + 𝟙 * v)) +
      ((A + (-𝟙) * u) * (A + (-𝟙) * u) * ((B + (-𝟙) * v) * (B + (-𝟙) * v)) +
      ((A + jb * u) * (A + jb * u) * ((B + j * v) * (B + j * v)) +
        (A + (-jb) * u) * (A + (-jb) * u) * ((B + (-j) * v) * (B + (-j) * v)))) =
      four * (A * A * (B * B) + (four * (A * B * (u * v)) + u * u * (v * v))) := by
  subst hb
  have hX := aux2 A B u v (j * u) (j * v) (jj hj u u) (jj hj v v) (jj hj u v)
  have s : (A + 𝟙 * u) * (A + 𝟙 * u) * ((B + 𝟙 * v) * (B + 𝟙 * v)) +
      ((A + (-𝟙) * u) * (A + (-𝟙) * u) * ((B + (-𝟙) * v) * (B + (-𝟙) * v)) +
      ((A + (-j) * u) * (A + (-j) * u) * ((B + j * v) * (B + j * v)) +
        (A + (- -j) * u) * (A + (- -j) * u) * ((B + (-j) * v) * (B + (-j) * v)))) =
      (A + u) * (A + u) * ((B + v) * (B + v)) + (A + -u) * (A + -u) * ((B + -v) * (B + -v)) +
        ((A + -(j * u)) * (A + -(j * u)) * ((B + j * v) * (B + j * v)) +
          (A + j * u) * (A + j * u) * ((B + -(j * v)) * (B + -(j * v)))) := by
    xring
  refine (s.trans (congrArg (fun t => (A + u) * (A + u) * ((B + v) * (B + v)) +
    (A + -u) * (A + -u) * ((B + -v) * (B + -v)) + t) hX)).trans ?_
  xring [two, four]

theorem ph1 {jb : F} (hb : jb = -j) (A B u v : F) :
    (A + 𝟙 * u) * (B + 𝟙 * v) + ((A + (-𝟙) * u) * (B + (-𝟙) * v) +
      ((A + jb * u) * (B + j * v) + (A + (-jb) * u) * (B + (-j) * v))) =
      four * (A * B + u * v) := by
  subst hb
  have hX := aux1 A B u v (j * u) (j * v) (jj hj u v)
  have s : (A + 𝟙 * u) * (B + 𝟙 * v) + ((A + (-𝟙) * u) * (B + (-𝟙) * v) +
      ((A + (-j) * u) * (B + j * v) + (A + (- -j) * u) * (B + (-j) * v))) =
      (A + u) * (B + v) + (A + -u) * (B + -v) +
        ((A + -(j * u)) * (B + j * v) + (A + j * u) * (B + -(j * v))) := by
    xring
  refine (s.trans (congrArg (fun t => (A + u) * (B + v) + (A + -u) * (B + -v) + t) hX)).trans ?_
  xring [two, four]

end Phase

/-! ### Node terms -/

/-- The integrand of the reproduction identity. -/
def tk (x y : P3 F) (z : P3 F) : F := kk x z * kk z y

theorem node3 (x y : P3 F) (e1 eb1 e2 eb2 : F) (c1 : e1† = eb1) (c2 : e2† = eb2) :
    tk x y (𝟙, e1, e2) =
      cu (x.1 + eb1 * x.2.1 + eb2 * x.2.2) * cu (y.1† + e1 * y.2.1† + e2 * y.2.2†) := by
  have a : hh x (𝟙, e1, e2) = x.1 + eb1 * x.2.1 + eb2 * x.2.2 := by
    have r : hh x (𝟙, e1, e2) = x.1 * 𝟙† + x.2.1 * e1† + x.2.2 * e2† := rfl
    rw [r, c1, c2]; xring
  have b : hh (𝟙, e1, e2) y = y.1† + e1 * y.2.1† + e2 * y.2.2† := by xring [hh]
  unfold tk kk
  rw [a, b]

theorem node2a (x y : P3 F) (e eb : F) (c : e† = eb) :
    tk x y (𝟙, e, 𝟘) = cu (x.1 + eb * x.2.1) * cu (y.1† + e * y.2.1†) := by
  have a : hh x (𝟙, e, 𝟘) = x.1 + eb * x.2.1 := by
    have r : hh x (𝟙, e, 𝟘) = x.1 * 𝟙† + x.2.1 * e† + x.2.2 * 𝟘† := rfl
    rw [r, c]; xring
  have b : hh (𝟙, e, 𝟘) y = y.1† + e * y.2.1† := by xring [hh]
  unfold tk kk
  rw [a, b]

theorem node2b (x y : P3 F) (e eb : F) (c : e† = eb) :
    tk x y (𝟙, 𝟘, e) = cu (x.1 + eb * x.2.2) * cu (y.1† + e * y.2.2†) := by
  have a : hh x (𝟙, 𝟘, e) = x.1 + eb * x.2.2 := by
    have r : hh x (𝟙, 𝟘, e) = x.1 * 𝟙† + x.2.1 * 𝟘† + x.2.2 * e† := rfl
    rw [r, c]; xring
  have b : hh (𝟙, 𝟘, e) y = y.1† + e * y.2.2† := by xring [hh]
  unfold tk kk
  rw [a, b]

theorem node2c (x y : P3 F) (e eb : F) (c : e† = eb) :
    tk x y (𝟘, 𝟙, e) = cu (x.2.1 + eb * x.2.2) * cu (y.2.1† + e * y.2.2†) := by
  have a : hh x (𝟘, 𝟙, e) = x.2.1 + eb * x.2.2 := by
    have r : hh x (𝟘, 𝟙, e) = x.1 * 𝟘† + x.2.1 * 𝟙† + x.2.2 * e† := rfl
    rw [r, c]; xring
  have b : hh (𝟘, 𝟙, e) y = y.2.1† + e * y.2.2† := by xring [hh]
  unfold tk kk
  rw [a, b]

theorem node1 (x y : P3 F) :
    tk x y (𝟙, 𝟘, 𝟘) + (tk x y (𝟘, 𝟙, 𝟘) + tk x y (𝟘, 𝟘, 𝟙)) =
      cu x.1 * cu (y.1†) + (cu x.2.1 * cu (y.2.1†) + cu x.2.2 * cu (y.2.2†)) := by
  xring [tk, kk, cu, hh]

theorem cneg : (-𝟙 : F)† = -𝟙 := by rw [cjN, cj1]

/-! ### The functional -/

def ph4 (j : F) (N : F → (P3 F → F) → F) : (P3 F → F) → F :=
  fad (N 𝟙) (fad (N (-𝟙)) (fad (N j) (N (-j))))

theorem PosComb.ph4 (j : F) {N : F → (P3 F → F) → F} (p : ∀ e, PosComb (N e)) :
    PosComb (ph4 j N) :=
  .add (p _) (.add (p _) (.add (p _) (p _)))

def E1 : (P3 F → F) → F := fad (fpt (𝟙, 𝟘, 𝟘)) (fad (fpt (𝟘, 𝟙, 𝟘)) (fpt (𝟘, 𝟘, 𝟙)))
def S01 (j : F) : (P3 F → F) → F := ph4 j fun e => fpt (𝟙, e, 𝟘)
def S02 (j : F) : (P3 F → F) → F := ph4 j fun e => fpt (𝟙, 𝟘, e)
def S12 (j : F) : (P3 F → F) → F := ph4 j fun e => fpt (𝟘, 𝟙, e)
def S012 (j : F) : (P3 F → F) → F := ph4 j fun e1 => ph4 j fun e2 => fpt (𝟙, e1, e2)

/-- Six times the reproducing functional. `hlf` is one half. -/
def M6 (j hlf : F) : (P3 F → F) → F :=
  fad (fad E1 (fad E1 E1))
    (fad (fsc hlf (fad (S01 j) (fad (S02 j) (S12 j)))) (fsc hlf (fsc hlf (S012 j))))

def D6 (X : (P3 F → F) → F) : (P3 F → F) → F := fad X (fad X (fad X (fad X (fad X X))))

/-- The reproducing functional. `s` is one sixth. -/
def Lr (j hlf s : F) : (P3 F → F) → F := D6 (fsc s (M6 j hlf))

theorem Lr_pos (j hlf s : F) : PosComb (Lr j hlf s) := by
  have e : PosComb (E1 : (P3 F → F) → F) := .add (.point _) (.add (.point _) (.point _))
  have m : PosComb (M6 j hlf) :=
    .add (.add e (.add e e))
      (.add (.scale _ (.add (.ph4 j fun _ => .point _)
        (.add (.ph4 j fun _ => .point _) (.ph4 j fun _ => .point _))))
        (.scale _ (.scale _ (.ph4 j fun _ => .ph4 j fun _ => .point _))))
  have q := PosComb.scale s m
  exact .add q (.add q (.add q (.add q (.add q q))))

section Values
variable {j : F} (hj : j * j = -𝟙) (hc : j† = -j)
include hj hc

theorem evS01 (x y : P3 F) : S01 j (tk x y) =
    four * (cu x.1 * cu (y.1†) + (nine * (x.1 * x.1 * (y.1† * y.1†) * (x.2.1 * y.2.1†)) +
      (nine * (x.1 * y.1† * (x.2.1 * x.2.1 * (y.2.1† * y.2.1†))) +
        cu x.2.1 * cu (y.2.1†)))) := by
  show tk x y (𝟙, 𝟙, 𝟘) + (tk x y (𝟙, -𝟙, 𝟘) + (tk x y (𝟙, j, 𝟘) + tk x y (𝟙, -j, 𝟘))) = _
  rw [node2a x y 𝟙 𝟙 cj1, node2a x y (-𝟙) (-𝟙) cneg, node2a x y j (j†) rfl,
    node2a x y (-j) (-(j†)) (cjN j)]
  exact ph3 hj hc _ _ _ _

theorem evS02 (x y : P3 F) : S02 j (tk x y) =
    four * (cu x.1 * cu (y.1†) + (nine * (x.1 * x.1 * (y.1† * y.1†) * (x.2.2 * y.2.2†)) +
      (nine * (x.1 * y.1† * (x.2.2 * x.2.2 * (y.2.2† * y.2.2†))) +
        cu x.2.2 * cu (y.2.2†)))) := by
  show tk x y (𝟙, 𝟘, 𝟙) + (tk x y (𝟙, 𝟘, -𝟙) + (tk x y (𝟙, 𝟘, j) + tk x y (𝟙, 𝟘, -j))) = _
  rw [node2b x y 𝟙 𝟙 cj1, node2b x y (-𝟙) (-𝟙) cneg, node2b x y j (j†) rfl,
    node2b x y (-j) (-(j†)) (cjN j)]
  exact ph3 hj hc _ _ _ _

theorem evS12 (x y : P3 F) : S12 j (tk x y) =
    four * (cu x.2.1 * cu (y.2.1†) +
      (nine * (x.2.1 * x.2.1 * (y.2.1† * y.2.1†) * (x.2.2 * y.2.2†)) +
      (nine * (x.2.1 * y.2.1† * (x.2.2 * x.2.2 * (y.2.2† * y.2.2†))) +
        cu x.2.2 * cu (y.2.2†)))) := by
  show tk x y (𝟘, 𝟙, 𝟙) + (tk x y (𝟘, 𝟙, -𝟙) + (tk x y (𝟘, 𝟙, j) + tk x y (𝟘, 𝟙, -j))) = _
  rw [node2c x y 𝟙 𝟙 cj1, node2c x y (-𝟙) (-𝟙) cneg, node2c x y j (j†) rfl,
    node2c x y (-j) (-(j†)) (cjN j)]
  exact ph3 hj hc _ _ _ _

omit hj hc in
theorem regroup (C1 C2 C3 C4 Q1 Q2 Q3 Q4 R1 R2 R3 R4 m n w : F) :
    four * (C1 + (nine * (Q1 * m) + (nine * (R1 * n) + w))) +
      (four * (C2 + (nine * (Q2 * m) + (nine * (R2 * n) + w))) +
      (four * (C3 + (nine * (Q3 * m) + (nine * (R3 * n) + w))) +
        four * (C4 + (nine * (Q4 * m) + (nine * (R4 * n) + w))))) =
      four * (C1 + (C2 + (C3 + C4)) + (nine * ((Q1 + (Q2 + (Q3 + Q4))) * m) +
        (nine * ((R1 + (R2 + (R3 + R4))) * n) + four * w))) := by
  xring [four, two]

theorem evS012 (x y : P3 F) : S012 j (tk x y) =
    four * (four * (cu x.1 * cu (y.1†) + (nine * (x.1 * x.1 * (y.1† * y.1†) * (x.2.1 * y.2.1†)) +
        (nine * (x.1 * y.1† * (x.2.1 * x.2.1 * (y.2.1† * y.2.1†))) + cu x.2.1 * cu (y.2.1†)))) +
      (nine * (four * (x.1 * x.1 * (y.1† * y.1†) + (four * (x.1 * y.1† * (x.2.1 * y.2.1†)) +
          x.2.1 * x.2.1 * (y.2.1† * y.2.1†))) * (x.2.2 * y.2.2†)) +
      (nine * (four * (x.1 * y.1† + x.2.1 * y.2.1†) * (x.2.2 * x.2.2 * (y.2.2† * y.2.2†))) +
        four * (cu x.2.2 * cu (y.2.2†))))) := by
  show (tk x y (𝟙, 𝟙, 𝟙) + (tk x y (𝟙, 𝟙, -𝟙) + (tk x y (𝟙, 𝟙, j) + tk x y (𝟙, 𝟙, -j)))) +
    ((tk x y (𝟙, -𝟙, 𝟙) + (tk x y (𝟙, -𝟙, -𝟙) + (tk x y (𝟙, -𝟙, j) + tk x y (𝟙, -𝟙, -j)))) +
    ((tk x y (𝟙, j, 𝟙) + (tk x y (𝟙, j, -𝟙) + (tk x y (𝟙, j, j) + tk x y (𝟙, j, -j)))) +
     (tk x y (𝟙, -j, 𝟙) + (tk x y (𝟙, -j, -𝟙) + (tk x y (𝟙, -j, j) + tk x y (𝟙, -j, -j)))))) = _
  rw [node3 x y 𝟙 𝟙 𝟙 𝟙 cj1 cj1, node3 x y 𝟙 𝟙 (-𝟙) (-𝟙) cj1 cneg,
    node3 x y 𝟙 𝟙 j (j†) cj1 rfl, node3 x y 𝟙 𝟙 (-j) (-(j†)) cj1 (cjN j),
    node3 x y (-𝟙) (-𝟙) 𝟙 𝟙 cneg cj1, node3 x y (-𝟙) (-𝟙) (-𝟙) (-𝟙) cneg cneg,
    node3 x y (-𝟙) (-𝟙) j (j†) cneg rfl, node3 x y (-𝟙) (-𝟙) (-j) (-(j†)) cneg (cjN j),
    node3 x y j (j†) 𝟙 𝟙 rfl cj1, node3 x y j (j†) (-𝟙) (-𝟙) rfl cneg,
    node3 x y j (j†) j (j†) rfl rfl, node3 x y j (j†) (-j) (-(j†)) rfl (cjN j),
    node3 x y (-j) (-(j†)) 𝟙 𝟙 (cjN j) cj1, node3 x y (-j) (-(j†)) (-𝟙) (-𝟙) (cjN j) cneg,
    node3 x y (-j) (-(j†)) j (j†) (cjN j) rfl,
    node3 x y (-j) (-(j†)) (-j) (-(j†)) (cjN j) (cjN j)]
  rw [ph3 hj hc (x.1 + 𝟙 * x.2.1) (y.1† + 𝟙 * y.2.1†) x.2.2 (y.2.2†),
    ph3 hj hc (x.1 + (-𝟙) * x.2.1) (y.1† + (-𝟙) * y.2.1†) x.2.2 (y.2.2†),
    ph3 hj hc (x.1 + j† * x.2.1) (y.1† + j * y.2.1†) x.2.2 (y.2.2†),
    ph3 hj hc (x.1 + (-(j†)) * x.2.1) (y.1† + (-j) * y.2.1†) x.2.2 (y.2.2†),
    regroup, ph3 hj hc x.1 (y.1†) x.2.1 (y.2.1†), ph2 hj hc x.1 (y.1†) x.2.1 (y.2.1†),
    ph1 hj hc x.1 (y.1†) x.2.1 (y.2.1†)]

omit hj hc in
theorem quarter {hlf : F} (h2 : two * hlf = 𝟙) (X Y Z : F) :
    hlf * hlf * (four * X + (four * Y + four * Z)) = X + (Y + Z) := by
  have e : hlf * hlf * (four * X + (four * Y + four * Z)) =
      two * hlf * (two * hlf) * (X + (Y + Z)) := by xring [four]
  rw [e, h2]; xring

omit hj hc in
theorem sixteenth {hlf : F} (h2 : two * hlf = 𝟙) (X1 X2 X3 m n w : F) :
    hlf * hlf * (hlf * hlf * (four * (four * X1 + (nine * (four * X2 * m) +
      (nine * (four * X3 * n) + four * w))))) =
      X1 + (nine * (X2 * m) + (nine * (X3 * n) + w)) := by
  have e : hlf * hlf * (hlf * hlf * (four * (four * X1 + (nine * (four * X2 * m) +
      (nine * (four * X3 * n) + four * w))))) =
      two * hlf * (two * hlf) * (two * hlf * (two * hlf)) *
        (X1 + (nine * (X2 * m) + (nine * (X3 * n) + w))) := by xring [four]
  rw [e, h2]; xring

theorem M6_value {hlf : F} (h2 : two * hlf = 𝟙) (x y : P3 F) :
    M6 j hlf (tk x y) = six * kk x y := by
  have hs : hlf† = hlf := self_conj_inv (by xring [two]) h2
  have e1 : E1 (tk x y) =
      cu x.1 * cu (y.1†) + (cu x.2.1 * cu (y.2.1†) + cu x.2.2 * cu (y.2.2†)) := node1 x y
  show E1 (tk x y) + (E1 (tk x y) + E1 (tk x y)) +
    (hlf * hlf† * (S01 j (tk x y) + (S02 j (tk x y) + S12 j (tk x y))) +
      hlf * hlf† * (hlf * hlf† * S012 j (tk x y))) = _
  rw [e1, evS01 hj hc, evS02 hj hc, evS12 hj hc, evS012 hj hc, hs, quarter h2, sixteenth h2]
  xring [kk, cu, hh, six, two, three, four, nine]

/-- The functional reproduces the kernel at every pair of projective points. -/
theorem Lr_reproduces {hlf s : F} (h2 : two * hlf = 𝟙) (h6 : six * s = 𝟙) :
    Reproduces (Lr j hlf s) := by
  intro x y
  have hs : s† = s := self_conj_inv (by xring [six, two, three]) h6
  show s * s† * M6 j hlf (tk x y) + (s * s† * M6 j hlf (tk x y) + (s * s† * M6 j hlf (tk x y) +
    (s * s† * M6 j hlf (tk x y) + (s * s† * M6 j hlf (tk x y) +
      s * s† * M6 j hlf (tk x y))))) = kk x y
  rw [M6_value hj hc h2, hs]
  have e : s * s * (six * kk x y) + (s * s * (six * kk x y) + (s * s * (six * kk x y) +
      (s * s * (six * kk x y) + (s * s * (six * kk x y) + s * s * (six * kk x y))))) =
      six * s * (six * s) * kk x y := by xring [six, two, three]
  rw [e, h6]; xring

/-- A finitely supported positive measure reproduces the cubic kernel. -/
theorem positive_reproduction : ∃ L : (P3 F → F) → F, PosComb L ∧ Reproduces L :=
  ⟨_, Lr_pos j (Fld.inv two) (Fld.inv six), Lr_reproduces hj hc (mulI two_ne) (mulI six_ne)⟩

/-- So the involution is not the identity. -/
theorem conj_not_id : ¬∀ a : F, a† = a := fun hid =>
  real_no_positive_reproduction hid (positive_reproduction hj hc)

end Values

#print axioms ph3
#print axioms evS012
#print axioms M6_value
#print axioms Lr_reproduces
#print axioms positive_reproduction
#print axioms conj_not_id
end Concise.ClaudeModel
