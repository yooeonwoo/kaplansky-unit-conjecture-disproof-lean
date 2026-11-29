/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import KaplanskyUnit.Defs
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full counterexample to Kaplansky's unit conjecture

We prove that the Promislow group `P = ⟨a, b | b⁻¹ a² b a², a⁻¹ b² a b²⟩` is torsion-free
and construct non-trivial units in `ℂ[P]` (Gardam, 2024) and in `𝔽_p[P]` for every prime `p`
(Murray, 2021), refuting Kaplansky's unit conjecture in every characteristic with a single
torsion-free group.
-/

namespace Promislow

open Kaplansky

abbrev Key := ℤ × ℤ × ℤ × Fin 4
def genA : PromislowGroup := PresentedGroup.of (0 : Fin 2)
def genB : PromislowGroup := PresentedGroup.of (1 : Fin 2)
def genC : PromislowGroup := genA * genB
def genX : PromislowGroup := genA ^ 2
def genY : PromislowGroup := genB ^ 2
def genZ : PromislowGroup := (genA * genB) ^ 2

def rep (i : Fin 4) : PromislowGroup :=
  if i = 0 then 1 else if i = 1 then genA else if i = 2 then genB else genA * genB

def normal (m n k : ℤ) : PromislowGroup := genX ^ m * genY ^ n * genZ ^ k

def word (p : Key) : PromislowGroup :=
  genX ^ p.1 * genY ^ p.2.1 * genZ ^ p.2.2.1 * rep p.2.2.2

theorem flip_of_rel {G : Type*} [Group G] (a x : G)
    (h : a⁻¹ * x * a * x = 1) : SemiconjBy a x x⁻¹ := by
  have h₁ : a⁻¹ * x * a = x⁻¹ := mul_eq_one_iff_eq_inv.mp h
  have h₂ : SemiconjBy a⁻¹ x x⁻¹ := (eq_mul_inv_iff_mul_eq).mpr h₁
  simpa using h₂.inv_inv_symm

theorem aY : SemiconjBy genA genY genY⁻¹ := by
  apply flip_of_rel
  have h := PresentedGroup.one_of_mem (rels :=
    { (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 0 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 0,
      (FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 1 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 1 })
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simpa [map_mul, map_inv, genA, genY, genB, PresentedGroup.of, pow_two, mul_assoc] using h

theorem bX : SemiconjBy genB genX genX⁻¹ := by
  apply flip_of_rel
  have h := PresentedGroup.one_of_mem (rels :=
    { (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 0 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 0,
      (FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 1 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 1 })
    (Set.mem_insert _ _)
  simpa [map_mul, map_inv, genA, genX, genB, PresentedGroup.of, pow_two, mul_assoc] using h

theorem xy_comm : Commute genX genY := by
  have h := bX.inv_right.mul_left bX
  simpa [genY, pow_two] using (show Commute genX (genB * genB) from h.symm)

theorem aInvY : genA⁻¹ * genY * genA = genY⁻¹ := by
  have h : genA⁻¹ * genY = genY⁻¹ * genA⁻¹ := by
    simpa only [inv_inv] using aY.inv_right.inv_symm_left.eq
  rw [h]
  group

theorem aZ : SemiconjBy genA genZ genZ⁻¹ := by
  have h : genZ * genA * genZ = genA := by
    calc
      genZ * genA * genZ = genA * genB * genA * (genB * genX) * genB * genA * genB := by
        dsimp [genZ, genX]
        simp only [pow_two]
        group
      _ = genA * genB * genA * (genX⁻¹ * genB) * genB * genA * genB := by rw [bX.eq]
      _ = genA * genB * (genA⁻¹ * genY * genA) * genB := by
        dsimp [genX, genY]
        simp only [pow_two]
        group
      _ = genA * genB * genY⁻¹ * genB := by rw [aInvY]
      _ = genA := by dsimp [genY]; group
  have h' := congrArg (fun t => genZ⁻¹ * t) h
  simpa [SemiconjBy, mul_assoc] using h'

theorem bZ : SemiconjBy genB genZ genZ⁻¹ := by
  have h₁ : SemiconjBy genA⁻¹ genZ genZ⁻¹ := by simpa using aZ.inv_right.inv_symm_left
  have h₂ : Commute (genA * genB) genZ := Commute.self_pow _ 2
  have h := h₁.mul_left h₂
  simpa using h

theorem xz_comm : Commute genX genZ := by
  have h := aZ.inv_right.mul_left aZ
  simpa only [genX, pow_two, Commute, SemiconjBy, inv_inv] using h.eq

theorem yz_comm : Commute genY genZ := by
  have h := bZ.inv_right.mul_left bZ
  simpa only [genY, pow_two, Commute, SemiconjBy, inv_inv] using h.eq

def cocycle (i j : Fin 4) : Key :=
  if i = 0 then (0, 0, 0, j) else
  if j = 0 then (0, 0, 0, i) else
  if i = 1 then
    if j = 1 then (1, 0, 0, 0) else if j = 2 then (0, 0, 0, 3) else (1, 0, 0, 2)
  else if i = 2 then
    if j = 1 then (-1, 1, -1, 3) else if j = 2 then (0, 1, 0, 0) else (-1, 0, -1, 1)
  else
    if j = 1 then (0, -1, 1, 2) else if j = 2 then (0, -1, 0, 1) else (0, 0, 1, 0)

def signX (i : Fin 4) : ℤ := if i = 0 ∨ i = 1 then 1 else -1
def signY (i : Fin 4) : ℤ := if i = 0 ∨ i = 2 then 1 else -1
def signZ (i : Fin 4) : ℤ := if i = 0 ∨ i = 3 then 1 else -1

def keyMul (p q : Key) : Key :=
  let c := cocycle p.2.2.2 q.2.2.2
  (p.1 + signX p.2.2.2 * q.1 + c.1,
   p.2.1 + signY p.2.2.2 * q.2.1 + c.2.1,
   p.2.2.1 + signZ p.2.2.2 * q.2.2.1 + c.2.2.1, c.2.2.2)

theorem ba_eq : genB * genA = genX⁻¹ * genY * genZ⁻¹ * (genA * genB) := by
  calc
    genB * genA = (genB * genX) * genA⁻¹ := by dsimp [genX]; group
    _ = genX⁻¹ * genB * genA⁻¹ := by rw [bX.eq]
    _ = genX⁻¹ * genY * genZ⁻¹ * (genA * genB) := by
      dsimp [genY, genZ]
      simp only [pow_two]
      group

theorem bab_eq : genB * (genA * genB) = genX⁻¹ * genZ⁻¹ * genA := by
  calc
    genB * (genA * genB) = (genX⁻¹ * genY * genZ⁻¹) * (genA * genY) := by
      rw [← mul_assoc, ba_eq]
      dsimp [genY]
      simp only [pow_two]
      group
    _ = (genX⁻¹ * genY * genZ⁻¹) * (genY⁻¹ * genA) := by rw [aY.eq]
    _ = genX⁻¹ * genZ⁻¹ * genA := by
      have h := yz_comm.inv_right
      rw [show genX⁻¹ * genY * genZ⁻¹ = genX⁻¹ * (genY * genZ⁻¹) by group, h.eq]
      group

theorem aba_eq : (genA * genB) * genA = genY⁻¹ * genZ * genB := by
  symm
  calc
    genY⁻¹ * genZ * genB = genY⁻¹ * genA * genB * (genA * genY) := by
      dsimp [genZ, genY]
      simp only [pow_two]
      group
    _ = genY⁻¹ * genA * genB * (genY⁻¹ * genA) := by rw [aY.eq]
    _ = genY⁻¹ * (genA * genY⁻¹) * genB * genA := by dsimp [genY]; group
    _ = (genA * genB) * genA := by rw [aY.inv_right.eq]; group

theorem rep_mul (i j : Fin 4) : word (cocycle i j) = rep i * rep j := by
  fin_cases i <;> fin_cases j <;> norm_num [cocycle, word, rep]
  all_goals first
    | exact ba_eq.symm
    | exact bab_eq.symm
    | exact aba_eq.symm
    | exact aY.eq.symm
    | (simp [genX, genY, genZ, pow_two, mul_assoc])

theorem normal_mul (m n k u v w : ℤ) :
    normal (m + u) (n + v) (k + w) = normal m n k * normal u v w := by
  have h₁ := (xy_comm.zpow_zpow u n).mul_right (xz_comm.zpow_zpow u k)
  have h₂ := yz_comm.zpow_zpow v k
  simp only [normal, zpow_add]
  calc
    genX ^ m * genX ^ u * (genY ^ n * genY ^ v) * (genZ ^ k * genZ ^ w) =
        genX ^ m * (genX ^ u * (genY ^ n * genZ ^ k)) * genY ^ v * genZ ^ w := by
      calc
        _ = genX ^ m * genX ^ u * genY ^ n * (genY ^ v * genZ ^ k) * genZ ^ w := by group
        _ = genX ^ m * genX ^ u * genY ^ n * (genZ ^ k * genY ^ v) * genZ ^ w := by rw [h₂.eq]
        _ = _ := by group
    _ = genX ^ m * ((genY ^ n * genZ ^ k) * genX ^ u) * genY ^ v * genZ ^ w := by rw [h₁.eq]
    _ = genX ^ m * genY ^ n * genZ ^ k * (genX ^ u * genY ^ v * genZ ^ w) := by group

theorem rep_normal (i : Fin 4) (m n k : ℤ) :
    rep i * normal m n k = normal (signX i * m) (signY i * n) (signZ i * k) * rep i := by
  have hax : Commute genA genX := Commute.self_pow _ 2
  have hby : Commute genB genY := Commute.self_pow _ 2
  have ha := (SemiconjBy.mul_right (hax.zpow_right m) (aY.zpow_right n)).mul_right (aZ.zpow_right k)
  have hb := ((bX.zpow_right m).mul_right (hby.zpow_right n)).mul_right (bZ.zpow_right k)
  have habx := SemiconjBy.mul_left hax.inv_right bX
  have haby := aY.mul_left hby
  have habz : Commute (genA * genB) genZ := Commute.self_pow _ 2
  have hab := ((habx.zpow_right m).mul_right (haby.zpow_right n)).mul_right (habz.zpow_right k)
  fin_cases i
  · simp [rep, normal, signX, signY, signZ]
  · simpa [rep, normal, signX, signY, signZ, zpow_neg, inv_zpow] using ha.eq
  · simpa [rep, normal, signX, signY, signZ, zpow_neg, inv_zpow] using hb.eq
  · simpa [rep, normal, signX, signY, signZ, zpow_neg, inv_zpow] using hab.eq

theorem word_mul (p q : Key) : word (keyMul p q) = word p * word q := by
  rcases p with ⟨m, n, k, i⟩
  rcases q with ⟨u, v, w, j⟩
  let c := cocycle i j
  change normal (m + signX i * u + c.1) (n + signY i * v + c.2.1)
    (k + signZ i * w + c.2.2.1) * rep c.2.2.2 =
    (normal m n k * rep i) * (normal u v w * rep j)
  rw [normal_mul, normal_mul]
  calc
    _ = (normal m n k * normal (signX i * u) (signY i * v) (signZ i * w)) * word c := by
      dsimp [word, normal]
      group
    _ = (normal m n k * normal (signX i * u) (signY i * v) (signZ i * w)) * (rep i * rep j) := by
      rw [rep_mul]
    _ = normal m n k * (normal (signX i * u) (signY i * v) (signZ i * w) * rep i) * rep j := by
      group
    _ = normal m n k * (rep i * normal u v w) * rep j := by rw [← rep_normal]
    _ = _ := by group

theorem word_zero : word (0, 0, 0, 0) = 1 := by simp [word, rep]

/- Faithfulness via the affine action on `ℤ³` -/

abbrev Point := ℤ × ℤ × ℤ

def affineA : Equiv.Perm Point where
  toFun p := (p.1 + 1, 1 - p.2.1, -p.2.2)
  invFun p := (p.1 - 1, 1 - p.2.1, -p.2.2)
  left_inv p := by rcases p with ⟨u, v, w⟩; ext <;> dsimp <;> omega
  right_inv p := by rcases p with ⟨u, v, w⟩; ext <;> dsimp <;> omega

def affineB : Equiv.Perm Point where
  toFun p := (-p.1, p.2.1 + 1, 1 - p.2.2)
  invFun p := (-p.1, p.2.1 - 1, 1 - p.2.2)
  left_inv p := by rcases p with ⟨u, v, w⟩; ext <;> dsimp <;> omega
  right_inv p := by rcases p with ⟨u, v, w⟩; ext <;> dsimp <;> omega

def affineGen (j : Fin 2) : Equiv.Perm Point := if j = 0 then affineA else affineB

def affineRep : Kaplansky.PromislowGroup →* Equiv.Perm Point :=
  PresentedGroup.toGroup (f := affineGen) (by
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of] <;>
      ext p <;> simp [affineGen, affineA, affineB, Equiv.Perm.mul_apply])

def translation (v : Point) : Multiplicative ℤ →* Equiv.Perm Point where
  toFun n := {
    toFun p := (p.1 + n.toAdd * v.1, p.2.1 + n.toAdd * v.2.1,
      p.2.2 + n.toAdd * v.2.2)
    invFun p := (p.1 - n.toAdd * v.1, p.2.1 - n.toAdd * v.2.1,
      p.2.2 - n.toAdd * v.2.2)
    left_inv p := by ext <;> dsimp <;> omega
    right_inv p := by ext <;> dsimp <;> omega }
  map_one' := by ext <;> simp
  map_mul' n m := by ext <;> dsimp <;> simp [add_mul] <;> ring

lemma translation_zpow (v : Point) (n : ℤ) :
    translation v (Multiplicative.ofAdd 1) ^ n = translation v (Multiplicative.ofAdd n) := by
  rw [← map_zpow]
  congr 1
  change Multiplicative.ofAdd (n • (1 : ℤ)) = _
  simp

lemma affineRep_A : affineRep genA = affineA := by
  simp [affineRep, genA, affineGen]

lemma affineRep_B : affineRep genB = affineB := by
  simp [affineRep, genB, affineGen]

lemma affineRep_X : affineRep genX = translation (2, 0, 0) (Multiplicative.ofAdd 1) := by
  simp only [genX, map_mul, affineRep_A, pow_two]
  ext p <;> simp [affineA, translation, Equiv.Perm.mul_apply]
  omega

lemma affineRep_Y : affineRep genY = translation (0, 2, 0) (Multiplicative.ofAdd 1) := by
  simp only [genY, map_mul, affineRep_B, pow_two]
  ext p <;> simp [affineB, translation, Equiv.Perm.mul_apply]
  omega

lemma affineRep_Z : affineRep genZ = translation (0, 0, -2) (Multiplicative.ofAdd 1) := by
  simp only [genZ, map_mul, affineRep_A, affineRep_B, pow_two]
  ext p <;> simp [affineA, affineB, translation, Equiv.Perm.mul_apply]
  omega

lemma affineRep_word (m n k : ℤ) (i : Fin 4) :
    affineRep (word (m, n, k, i)) (0, 0, 0) =
      (2 * m + (if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 0 else 1),
       2 * n + (if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 1 else 0),
       -2 * k + (if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 1 else -1)) := by
  simp only [word, map_mul, map_zpow, affineRep_X, affineRep_Y, affineRep_Z,
    translation_zpow, Equiv.Perm.mul_apply]
  fin_cases i <;>
    simp [rep, affineRep_A, affineRep_B, affineA, affineB, translation,
      Equiv.Perm.mul_apply] <;> ring_nf <;> simp

theorem word_injective : Function.Injective word := by
  rintro ⟨m, n, k, i⟩ ⟨m', n', k', j⟩ h
  have h' := congrArg (fun g => affineRep g (0, 0, 0)) h
  rw [affineRep_word, affineRep_word] at h'
  fin_cases i <;> fin_cases j <;> simp at h' ⊢ <;> omega

/- Surjectivity of normal words and torsion-freeness -/

theorem word_surjective : Function.Surjective word := by
  intro g
  refine QuotientGroup.induction_on g fun w => ?_
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · exact ⟨(0, 0, 0, 0), word_zero⟩
  · intro i
    fin_cases i
    · exact ⟨(0, 0, 0, 1), by simp only [word, rep, zpow_zero, one_mul]; rfl⟩
    · exact ⟨(0, 0, 0, 2), by simp only [word, rep, zpow_zero, one_mul]; rfl⟩
  · intro i _
    fin_cases i
    · refine ⟨(-1, 0, 0, 1), ?_⟩
      change genX ^ (-1 : ℤ) * genY ^ (0 : ℤ) * genZ ^ (0 : ℤ) * genA = genA⁻¹
      simp only [zpow_neg_one, zpow_zero, mul_one, genX, pow_two]
      group
    · refine ⟨(0, -1, 0, 2), ?_⟩
      change genX ^ (0 : ℤ) * genY ^ (-1 : ℤ) * genZ ^ (0 : ℤ) * genB = genB⁻¹
      simp only [zpow_neg_one, zpow_zero, one_mul, mul_one, genY, pow_two]
      group
  · intro x y hx hy
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    refine ⟨keyMul p q, ?_⟩
    rw [word_mul, hp, hq]
    rfl

theorem word_zero_pow (m n k : ℤ) (r : ℕ) :
    word (m, n, k, 0) ^ r = word (r * m, r * n, r * k, 0) := by
  induction r with
  | zero => simp [word_zero]
  | succ r ih =>
    rw [pow_succ, ih, ← word_mul]
    apply congrArg word
    simp only [keyMul, cocycle, signX, signY, signZ, ↓reduceIte, one_mul, add_zero, true_or]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> push_cast <;> ring

theorem word_zero_pow_eq_one {m n k : ℤ} {r : ℕ} (hr : 0 < r)
    (h : word (m, n, k, 0) ^ r = 1) : m = 0 ∧ n = 0 ∧ k = 0 := by
  rw [word_zero_pow, ← word_zero] at h
  have h' := word_injective h
  simp only [Prod.mk.injEq] at h'
  have hr' : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  exact ⟨(mul_eq_zero.mp h'.1).resolve_left hr',
    (mul_eq_zero.mp h'.2.1).resolve_left hr',
    (mul_eq_zero.mp h'.2.2.1).resolve_left hr'⟩

lemma keyMul_sq_1 (m n k : ℤ) :
    keyMul (m, n, k, 1) (m, n, k, 1) = (2 * m + 1, 0, 0, 0) := by
  change (m + 1 * m + 1, n + -1 * n + 0, k + -1 * k + 0, 0) = (2 * m + 1, 0, 0, 0)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> ring

lemma keyMul_sq_2 (m n k : ℤ) :
    keyMul (m, n, k, 2) (m, n, k, 2) = (0, 2 * n + 1, 0, 0) := by
  change (m + -1 * m + 0, n + 1 * n + 1, k + -1 * k + 0, 0) = (0, 2 * n + 1, 0, 0)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> ring

lemma keyMul_sq_3 (m n k : ℤ) :
    keyMul (m, n, k, 3) (m, n, k, 3) = (0, 0, 2 * k + 1, 0) := by
  change (m + -1 * m + 0, n + -1 * n + 0, k + 1 * k + 1, 0) = (0, 0, 2 * k + 1, 0)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> ring

theorem torsionFree : Monoid.IsTorsionFree PromislowGroup := by
  intro g hg hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨r, hr, hgr⟩ := hfin
  obtain ⟨⟨m, n, k, i⟩, rfl⟩ := word_surjective g
  have hsq : (word (m, n, k, i) ^ 2) ^ r = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hgr, one_pow]
  fin_cases i
  · obtain ⟨rfl, rfl, rfl⟩ := word_zero_pow_eq_one hr hgr
    exact hg word_zero
  · change (word (m, n, k, 1) ^ 2) ^ r = 1 at hsq
    rw [pow_two, ← word_mul, keyMul_sq_1] at hsq
    have := (word_zero_pow_eq_one hr hsq).1
    omega
  · change (word (m, n, k, 2) ^ 2) ^ r = 1 at hsq
    rw [pow_two, ← word_mul, keyMul_sq_2] at hsq
    have := (word_zero_pow_eq_one hr hsq).2.1
    omega
  · change (word (m, n, k, 3) ^ 2) ^ r = 1 at hsq
    rw [pow_two, ← word_mul, keyMul_sq_3] at hsq
    have := (word_zero_pow_eq_one hr hsq).2.2
    omega

end Promislow

namespace Gardam

open Kaplansky Promislow

abbrev Coeff := ℤ × ℤ × ℤ × ℤ

def czero : Coeff := (0, 0, 0, 0)
def cone : Coeff := (1, 0, 0, 0)
def cadd (a b : Coeff) : Coeff :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
def cmul (a b : Coeff) : Coeff :=
  (a.1 * b.1 - a.2.1 * b.2.2.2 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.1,
   a.1 * b.2.1 + a.2.1 * b.1 - a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1,
   a.1 * b.2.2.1 + a.2.1 * b.2.1 + a.2.2.1 * b.1 - a.2.2.2 * b.2.2.2,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 + a.2.2.2 * b.1)

def embed (ζ : ℂ) (a : Coeff) : ℂ :=
  a.1 + a.2.1 * ζ + a.2.2.1 * ζ ^ 2 + a.2.2.2 * ζ ^ 3

@[simp] theorem embed_zero (ζ : ℂ) : embed ζ czero = 0 := by simp [embed, czero]
@[simp] theorem embed_one (ζ : ℂ) : embed ζ cone = 1 := by simp [embed, cone]

theorem embed_add (ζ : ℂ) (a b : Coeff) :
    embed ζ (cadd a b) = embed ζ a + embed ζ b := by
  simp only [embed, cadd, Int.cast_add]
  ring

theorem embed_mul (ζ : ℂ) (hζ : ζ ^ 4 = -1) (a b : Coeff) :
    embed ζ (cmul a b) = embed ζ a * embed ζ b := by
  simp only [embed, cmul, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linear_combination -(a.2.1 * b.2.2.2 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.1 +
    (a.2.2.1 * b.2.2.2 + a.2.2.2 * b.2.2.1) * ζ + a.2.2.2 * b.2.2.2 * ζ ^ 2) * hζ

abbrev Terms := List (Key × Coeff)

noncomputable def evalList (ζ : ℂ) (w : Key → PromislowGroup) :
    Terms → MonoidAlgebra ℂ PromislowGroup
  | [] => 0
  | (k, c) :: xs => MonoidAlgebra.single (w k) (embed ζ c) + evalList ζ w xs

def insertTerm (k : Key) (c : Coeff) : Terms → Terms
  | [] => if c = czero then [] else [(k, c)]
  | (j, d) :: xs =>
    if k = j then
      if cadd c d = czero then xs else (j, cadd c d) :: xs
    else (j, d) :: insertTerm k c xs

theorem eval_insert (ζ : ℂ) (w : Key → PromislowGroup)
    (k : Key) (c : Coeff) (xs : Terms) :
    evalList ζ w (insertTerm k c xs) =
      MonoidAlgebra.single (w k) (embed ζ c) + evalList ζ w xs := by
  induction xs with
  | nil =>
    simp only [insertTerm]
    split_ifs with h
    · subst c
      simp [evalList]
    · simp [evalList]
  | cons x xs ih =>
    obtain ⟨j, d⟩ := x
    simp only [insertTerm]
    split_ifs with h hzero
    · subst j
      have hh := congrArg (embed ζ) hzero
      simp only [embed_add, embed_zero] at hh
      simp only [evalList]
      rw [← add_assoc, ← MonoidAlgebra.single_add, hh]
      simp
    · subst j
      simp only [evalList, embed_add, MonoidAlgebra.single_add]
      abel
    · simp only [evalList, ih]
      abel

def mulRow (km : Key → Key → Key) (x : Key × Coeff) : Terms → Terms → Terms
  | [], acc => acc
  | (k, c) :: xs, acc =>
    insertTerm (km x.1 k) (cmul x.2 c) (mulRow km x xs acc)

def mulList (km : Key → Key → Key) : Terms → Terms → Terms
  | [], _ => []
  | x :: xs, ys => mulRow km x ys (mulList km xs ys)

theorem eval_mulRow (ζ : ℂ) (hζ : ζ ^ 4 = -1)
    (w : Key → PromislowGroup) (km : Key → Key → Key)
    (hw : ∀ p q, w (km p q) = w p * w q)
    (x : Key × Coeff) (ys acc : Terms) :
    evalList ζ w (mulRow km x ys acc) =
      MonoidAlgebra.single (w x.1) (embed ζ x.2) * evalList ζ w ys +
        evalList ζ w acc := by
  induction ys with
  | nil => simp [mulRow, evalList]
  | cons y ys ih =>
    obtain ⟨k, c⟩ := y
    simp only [mulRow, eval_insert, ih, evalList, mul_add, MonoidAlgebra.single_mul_single,
      embed_mul ζ hζ, hw]
    abel

theorem eval_mul (ζ : ℂ) (hζ : ζ ^ 4 = -1)
    (w : Key → PromislowGroup) (km : Key → Key → Key)
    (hw : ∀ p q, w (km p q) = w p * w q)
    (xs ys : Terms) :
    evalList ζ w (mulList km xs ys) = evalList ζ w xs * evalList ζ w ys := by
  induction xs with
  | nil => simp [mulList, evalList]
  | cons x xs ih =>
    obtain ⟨k, c⟩ := x
    rw [mulList, eval_mulRow ζ hζ w km hw, ih]
    simp [evalList, add_mul]

/-- Gardam's 21-term unit and its inverse in the basis of powers of an eighth root of unity. -/
def alpha : Terms := [
    ((0, 0, 0, 0), (1, 0, 0, 0)), ((1, 0, -1, 0), (0, 0, 1, 0)),
    ((-1, 0, -1, 0), (0, 0, -1, 0)), ((0, 1, -1, 0), (0, 0, -1, 0)),
    ((0, -1, -1, 0), (0, 0, 1, 0)), ((-1, 0, 0, 1), (0, 0, 0, -1)),
    ((0, 0, 0, 1), (0, 1, 0, 0)), ((-1, -1, 1, 1), (0, -1, 0, 0)),
    ((0, 1, 1, 1), (0, 0, 0, 1)), ((-1, -1, 1, 2), (0, 1, 0, 0)),
    ((1, 0, 1, 2), (0, 0, 0, -1)), ((0, -1, 2, 2), (0, 0, 0, 1)),
    ((0, 0, 2, 2), (0, -1, 0, 0)), ((-1, 0, -1, 3), (1, 0, 0, 0)),
    ((0, 1, -1, 3), (1, 0, 0, 0)), ((0, 0, -1, 3), (0, 0, -1, 0)),
    ((-1, 1, -1, 3), (0, 0, 1, 0)), ((-1, 0, -2, 3), (-1, 0, 0, 0)),
    ((0, 1, -2, 3), (-1, 0, 0, 0)), ((0, 0, -2, 3), (0, 0, -1, 0)),
    ((-1, 1, -2, 3), (0, 0, 1, 0))]

def beta : Terms := [
    ((0, 0, 0, 0), (1, 0, 0, 0)), ((-1, 0, 1, 0), (0, 0, 1, 0)),
    ((1, 0, 1, 0), (0, 0, -1, 0)), ((0, 1, 1, 0), (0, 0, 1, 0)),
    ((0, -1, 1, 0), (0, 0, -1, 0)), ((0, 0, 0, 1), (0, -1, 0, 0)),
    ((-1, 0, 0, 1), (0, 0, 0, 1)), ((0, 1, 1, 1), (0, 0, 0, -1)),
    ((-1, -1, 1, 1), (0, 1, 0, 0)), ((-1, -1, 1, 2), (0, -1, 0, 0)),
    ((1, 0, 1, 2), (0, 0, 0, 1)), ((0, -1, 2, 2), (0, 0, 0, -1)),
    ((0, 0, 2, 2), (0, 1, 0, 0)), ((-1, 1, 0, 3), (0, 0, -1, 0)),
    ((0, 0, 0, 3), (0, 0, 1, 0)), ((0, 1, 0, 3), (1, 0, 0, 0)),
    ((-1, 0, 0, 3), (1, 0, 0, 0)), ((-1, 1, 1, 3), (0, 0, -1, 0)),
    ((0, 0, 1, 3), (0, 0, 1, 0)), ((0, 1, 1, 3), (-1, 0, 0, 0)),
    ((-1, 0, 1, 3), (-1, 0, 0, 0))]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem forward : mulList keyMul alpha beta = [((0, 0, 0, 0), cone)] := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem backward : mulList keyMul beta alpha = [((0, 0, 0, 0), cone)] := by
  decide +kernel

def coeffAt (p : Key) : Terms → Coeff
  | [] => czero
  | (q, c) :: xs => if q = p then cadd c (coeffAt p xs) else coeffAt p xs

theorem eval_coeff (ζ : ℂ) (p : Key) (xs : Terms) :
    (evalList ζ word xs).coeff (word p) = embed ζ (coeffAt p xs) := by
  classical
  induction xs with
  | nil => simp [evalList, coeffAt]
  | cons t xs ih =>
    obtain ⟨q, c⟩ := t
    by_cases h : q = p <;>
      simp [evalList, coeffAt, MonoidAlgebra.coeff_add,
        word_injective.eq_iff, h, ih, embed_add]

theorem nontrivial (ζ : ℂ) (hζ : ζ ^ 2 = Complex.I) :
    ¬ Kaplansky.IsTrivialUnit (evalList ζ word alpha) := by
  classical
  let p : Key := (0, 0, 0, 0)
  let q : Key := (1, 0, -1, 0)
  have hp : coeffAt p alpha = cone := by decide
  have hq : coeffAt q alpha = (0, 0, 1, 0) := by decide
  rintro ⟨k, g, hg⟩
  have supp (r : Key) (hn : embed ζ (coeffAt r alpha) ≠ 0) : g = word r := by
    by_contra h
    apply hn
    rw [← eval_coeff, hg]
    simp [h]
  have h₁ := supp p (by simp [hp])
  have h₂ := supp q (by simp [hq, embed, hζ])
  exact (by decide : p ≠ q) (word_injective (h₁.symm.trans h₂))

theorem complex_unit :
    ∃ (u : (MonoidAlgebra ℂ PromislowGroup)ˣ), ¬ IsTrivialUnit u.val := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq Complex.I (n := 2) (by decide)
  have h₄ : ζ ^ 4 = -1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hζ, Complex.I_sq]
  have inverse_of (xs ys : Terms)
      (h : mulList keyMul xs ys = [((0, 0, 0, 0), cone)]) :
      evalList ζ word xs * evalList ζ word ys = 1 := by
    rw [← eval_mul ζ h₄ word keyMul word_mul, h]
    simp [evalList, word_zero, ← MonoidAlgebra.one_def]
  exact ⟨⟨_, _, inverse_of alpha beta forward, inverse_of beta alpha backward⟩, nontrivial ζ hζ⟩

end Gardam

namespace Murray

open Kaplansky Promislow

def coord (v : ℤ × ℤ × ℤ) : PromislowGroup := normal v.1 v.2.1 v.2.2

theorem coord_zero : coord 0 = 1 := by simp [coord, normal]

theorem coord_add (v w : ℤ × ℤ × ℤ) : coord (v + w) = coord v * coord w :=
  normal_mul v.1 v.2.1 v.2.2 w.1 w.2.1 w.2.2

theorem coord_eq_word (v : ℤ × ℤ × ℤ) : coord v = word (v.1, v.2.1, v.2.2, 0) := by
  simp [coord, word, normal, rep]

theorem mov_a (i j k : ℤ) : genA * coord (i, j, k) = coord (i, -j, -k) * genA := by
  simpa [coord, rep, signX, signY, signZ] using rep_normal 1 i j k

theorem mov_b (i j k : ℤ) : genB * coord (i, j, k) = coord (-i, j, -k) * genB := by
  simpa [coord, rep, signX, signY, signZ] using rep_normal 2 i j k

theorem mov_c (i j k : ℤ) : genC * coord (i, j, k) = coord (-i, -j, k) * genC := by
  simpa [coord, genC, rep, signX, signY, signZ] using rep_normal 3 i j k

theorem aa : genA * genA = coord (1, 0, 0) := by
  simpa [cocycle, word, rep, coord, normal] using (rep_mul 1 1).symm

theorem ab : genA * genB = genC := rfl

theorem ac : genA * genC = coord (1, 0, 0) * genB := by
  simpa [cocycle, word, rep, coord, normal, genC] using (rep_mul 1 3).symm

theorem ba : genB * genA = coord (-1, 1, -1) * genC := by
  simpa [cocycle, word, rep, coord, normal, genC] using (rep_mul 2 1).symm

theorem bb : genB * genB = coord (0, 1, 0) := by
  simpa [cocycle, word, rep, coord, normal] using (rep_mul 2 2).symm

theorem bc : genB * genC = coord (-1, 0, -1) * genA := by
  simpa [cocycle, word, rep, coord, normal, genC] using (rep_mul 2 3).symm

theorem ca : genC * genA = coord (0, -1, 1) * genB := by
  simpa [cocycle, word, rep, coord, normal, genC] using (rep_mul 3 1).symm

theorem cb : genC * genB = coord (0, -1, 0) * genA := by
  simpa [cocycle, word, rep, coord, normal, genC] using (rep_mul 3 2).symm

theorem cc : genC * genC = coord (0, 0, 1) := by
  simpa [cocycle, word, rep, coord, normal, genC] using (rep_mul 3 3).symm

/-- The three variables, their inverses, and the two values of the factor h. -/
structure LaurentFrame (R : Type*) where
  x : R
  xi : R
  y : R
  yi : R
  z : R
  zi : R
  h : R
  hi : R

namespace LaurentFrame

variable {R : Type*} (v : LaurentFrame R)

def invertYZ : LaurentFrame R := ⟨v.x, v.xi, v.yi, v.y, v.zi, v.z, v.hi, v.h⟩
def invertXZ : LaurentFrame R := ⟨v.xi, v.x, v.y, v.yi, v.zi, v.z, v.hi, v.h⟩
def invertXY : LaurentFrame R := ⟨v.xi, v.x, v.yi, v.y, v.z, v.zi, v.h, v.hi⟩

variable [CommRing R]

def coeffP : R := (1 + v.x) * (1 + v.y) * (1 + v.z) * v.h
def coeffQ : R := ((1 + v.x) * (v.xi + v.yi) + (1 + v.yi) * (1 + v.zi)) * v.h
def coeffR : R := ((1 + v.yi) * (v.x + v.y) + (1 + v.x) * (1 + v.z)) * v.h
def coeffS : R := v.zi + (4 + v.x + v.xi + v.y + v.yi) * v.h

/-- The four coefficients of the proposed inverse. -/
def invP : R := v.xi * v.invertYZ.coeffP
def invQ : R := -v.xi * v.coeffQ
def invR : R := -v.yi * v.coeffR
def invS : R := v.zi * v.invertYZ.coeffS

end LaurentFrame

open LaurentFrame

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 4000000 in
theorem inverse_mul_coeffs (v : LaurentFrame R)
    (hx : v.x * v.xi = 1) (hy : v.y * v.yi = 1) (hz : v.z * v.zi = 1)
    (hh : v.zi * (1 - v.z) ^ 2 * v.h * v.hi = v.z * v.h + v.zi * v.hi) :
    v.invP * v.coeffP + v.x * v.invQ * v.invertYZ.coeffQ +
      v.y * v.invR * v.invertXZ.coeffR + v.z * v.invS * v.invertXY.coeffS = 1 ∧
    v.invP * v.coeffQ + v.invQ * v.invertYZ.coeffP +
      v.xi * v.zi * v.invR * v.invertXZ.coeffS + v.yi * v.invS * v.invertXY.coeffR = 0 ∧
    v.invP * v.coeffR + v.x * v.invQ * v.invertYZ.coeffS +
      v.invR * v.invertXZ.coeffP + v.yi * v.z * v.invS * v.invertXY.coeffQ = 0 ∧
    v.invP * v.coeffS + v.invQ * v.invertYZ.coeffR +
      v.xi * v.y * v.zi * v.invR * v.invertXZ.coeffQ + v.invS * v.invertXY.coeffP = 0 := by
  rcases v with ⟨x, xi, y, yi, z, zi, h, hi⟩
  simp only [invP, invQ, invR, invS, coeffP, coeffQ,
    coeffR, coeffS, invertYZ, invertXZ, invertXY] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind only

set_option maxHeartbeats 4000000 in
theorem mul_inverse_coeffs (v : LaurentFrame R)
    (hx : v.x * v.xi = 1) (hy : v.y * v.yi = 1) (hz : v.z * v.zi = 1)
    (hh : v.zi * (1 - v.z) ^ 2 * v.h * v.hi = v.z * v.h + v.zi * v.hi) :
    v.coeffP * v.invP + v.x * v.coeffQ * v.invertYZ.invQ +
      v.y * v.coeffR * v.invertXZ.invR + v.z * v.coeffS * v.invertXY.invS = 1 ∧
    v.coeffP * v.invQ + v.coeffQ * v.invertYZ.invP +
      v.xi * v.zi * v.coeffR * v.invertXZ.invS + v.yi * v.coeffS * v.invertXY.invR = 0 ∧
    v.coeffP * v.invR + v.x * v.coeffQ * v.invertYZ.invS +
      v.coeffR * v.invertXZ.invP + v.yi * v.z * v.coeffS * v.invertXY.invQ = 0 ∧
    v.coeffP * v.invS + v.coeffQ * v.invertYZ.invR +
      v.xi * v.y * v.zi * v.coeffR * v.invertXZ.invQ + v.coeffS * v.invertXY.invP = 0 := by
  rcases v with ⟨x, xi, y, yi, z, zi, h, hi⟩
  simp only [invP, invQ, invR, invS, coeffP, coeffQ,
    coeffR, coeffS, invertYZ, invertXZ, invertXY] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind only

noncomputable section

abbrev L (p : ℕ) := AddMonoidAlgebra (ZMod p) (ℤ × ℤ × ℤ)
abbrev GA (p : ℕ) := MonoidAlgebra (ZMod p) PromislowGroup
abbrev basis (p : ℕ) := MonoidAlgebra.of (ZMod p) PromislowGroup
def m (p : ℕ) (v : ℤ × ℤ × ℤ) : L p := AddMonoidAlgebra.single v 1

def coordHom : Multiplicative (ℤ × ℤ × ℤ) →* PromislowGroup where
  toFun v := coord v.toAdd
  map_one' := coord_zero
  map_mul' v w := coord_add v.toAdd w.toAdd

def emb (p : ℕ) : L p →+* GA p :=
  (AddMonoidAlgebra.lift (ZMod p) (GA p) _ ((basis p).comp coordHom)).toRingHom

lemma emb_single (p : ℕ) (v : ℤ × ℤ × ℤ) (t : ZMod p) :
    emb p (AddMonoidAlgebra.single v t) = MonoidAlgebra.single (coord v) t := by
  simp [emb, coordHom, basis, MonoidAlgebra.of_apply]

lemma emb_m (p : ℕ) (v : ℤ × ℤ × ℤ) : emb p (m p v) = basis p (coord v) :=
  emb_single p v 1

lemma m_mul (p : ℕ) (v w : ℤ × ℤ × ℤ) : m p v * m p w = m p (v + w) := by
  simp [m, AddMonoidAlgebra.single_mul_single]

def flipA : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ) where
  toFun v := (v.1, -v.2.1, -v.2.2)
  map_zero' := by decide
  map_add' v w := by ext <;> simp [add_comm]

def flipB : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ) where
  toFun v := (-v.1, v.2.1, -v.2.2)
  map_zero' := by decide
  map_add' v w := by ext <;> simp [add_comm]

def flipC : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ) where
  toFun v := (-v.1, -v.2.1, v.2.2)
  map_zero' := by decide
  map_add' v w := by ext <;> simp [add_comm]

abbrev twist (p : ℕ) (f : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ)) :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod p) f

lemma twist_m (p : ℕ) (f) (v) : twist p f (m p v) = m p (f v) := by
  simp [twist, m]

lemma basis_move (p : ℕ) (g : PromislowGroup) (f : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ))
    (hg : ∀ v, g * coord v = coord (f v) * g) (u : L p) :
    basis p g * emb p u = emb p (twist p f u) * basis p g := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, mul_add, add_mul, hu, hv]
  | single v t =>
    simp [twist, emb_single, basis, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, hg]

def pack (p : ℕ) (P Q R S : L p) : GA p :=
  emb p P + emb p Q * basis p genA + emb p R * basis p genB + emb p S * basis p genC

lemma rowTerm (p : ℕ) (g k : PromislowGroup) (f : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ))
    (hg : ∀ v, g * coord v = coord (f v) * g) (u : L p) :
    basis p g * (emb p u * basis p k) = emb p (twist p f u) * basis p (g * k) := by
  rw [← mul_assoc, basis_move p g f hg, mul_assoc, ← map_mul]

lemma scale_pack (p : ℕ) (t P Q R S : L p) :
    emb p t * pack p P Q R S = pack p (t * P) (t * Q) (t * R) (t * S) := by
  simp only [pack, map_mul, mul_add, mul_assoc]

lemma add_pack (p : ℕ) (P Q R S E F G H : L p) :
    pack p P Q R S + pack p E F G H = pack p (P + E) (Q + F) (R + G) (S + H) := by
  simp only [pack, map_add, add_mul]
  abel

lemma row_a (p : ℕ) (P Q R S : L p) : basis p genA * pack p P Q R S =
    pack p (twist p flipA Q * m p (1, 0, 0)) (twist p flipA P)
      (twist p flipA S * m p (1, 0, 0)) (twist p flipA R) := by
  have hg : ∀ v, genA * coord v = coord (flipA v) * genA := fun v ↦ mov_a v.1 v.2.1 v.2.2
  simp only [pack, mul_add, rowTerm p genA _ flipA hg, basis_move p genA flipA hg,
    aa, ab, ac, map_mul, emb_m, mul_assoc]
  abel

lemma row_b (p : ℕ) (P Q R S : L p) : basis p genB * pack p P Q R S =
    pack p (twist p flipB R * m p (0, 1, 0)) (twist p flipB S * m p (-1, 0, -1))
      (twist p flipB P) (twist p flipB Q * m p (-1, 1, -1)) := by
  have hg : ∀ v, genB * coord v = coord (flipB v) * genB := fun v ↦ mov_b v.1 v.2.1 v.2.2
  simp only [pack, mul_add, rowTerm p genB _ flipB hg, basis_move p genB flipB hg,
    ba, bb, bc, map_mul, emb_m, mul_assoc]
  abel

lemma row_c (p : ℕ) (P Q R S : L p) : basis p genC * pack p P Q R S =
    pack p (twist p flipC S * m p (0, 0, 1)) (twist p flipC R * m p (0, -1, 0))
      (twist p flipC Q * m p (0, -1, 1)) (twist p flipC P) := by
  have hg : ∀ v, genC * coord v = coord (flipC v) * genC := fun v ↦ mov_c v.1 v.2.1 v.2.2
  simp only [pack, mul_add, rowTerm p genC _ flipC hg, basis_move p genC flipC hg,
    ca, cb, cc, map_mul, emb_m, mul_assoc]
  abel

set_option maxHeartbeats 1500000 in
lemma pack_mul (p : ℕ) (E F G H P Q R S : L p) :
    pack p E F G H * pack p P Q R S = pack p
      (E * P + m p (1, 0, 0) * F * twist p flipA Q + m p (0, 1, 0) * G * twist p flipB R +
        m p (0, 0, 1) * H * twist p flipC S)
      (E * Q + F * twist p flipA P + (m p (-1, 0, 0) * m p (0, 0, -1)) * G * twist p flipB S +
        m p (0, -1, 0) * H * twist p flipC R)
      (E * R + m p (1, 0, 0) * F * twist p flipA S + G * twist p flipB P +
        (m p (0, -1, 0) * m p (0, 0, 1)) * H * twist p flipC Q)
      (E * S + F * twist p flipA R +
        (m p (-1, 0, 0) * m p (0, 1, 0) * m p (0, 0, -1)) * G * twist p flipB Q +
        H * twist p flipC P) := by
  conv_lhs => lhs; unfold pack
  simp only [add_mul, mul_assoc, row_a, row_b, row_c, scale_pack, add_pack, m_mul,
    Prod.mk_add_mk, add_zero, zero_add]
  congr 1 <;> ring

lemma murray_frobenius {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (z zi : R) (hz : z * zi = 1) :
    zi * (1 - z) ^ 2 * (1 - z) ^ (p - 2) * (1 - zi) ^ (p - 2) =
      z * (1 - z) ^ (p - 2) + zi * (1 - zi) ^ (p - 2) := by
  have hp2 := hp.out.two_le
  have fac (t : R) : t ^ 2 * t ^ (p - 2) = t ^ p := by
    rw [← pow_add, show 2 + (p - 2) = p by omega]
  have hs : (-1 : R) ^ (p - 2) = -1 := by
    calc
      _ = (-1 : R) ^ p := by simpa using fac (-1)
      _ = -1 := by simpa [zero_pow hp.out.ne_zero] using sub_pow_char (p := p) (0 : R) 1
  have hinv : z * (1 - zi) = (-1) * (1 - z) := by rw [mul_sub, hz]; ring
  have hpow : z ^ (p - 2) * (1 - zi) ^ (p - 2) = -(1 - z) ^ (p - 2) := by
    rw [← mul_pow, hinv, mul_pow, hs, neg_one_mul]
  have hred : zi * z ^ p * (1 - zi) ^ (p - 2) = -(z * (1 - z) ^ (p - 2)) := by
    calc
      _ = (z * zi) * z * (z ^ (p - 2) * (1 - zi) ^ (p - 2)) := by rw [← fac z]; ring
      _ = _ := by rw [hz, hpow]; ring
  calc
    _ = zi * (1 - z) ^ p * (1 - zi) ^ (p - 2) := by rw [← fac (1 - z)]; ring
    _ = _ := by rw [sub_pow_char, one_pow]; linear_combination -hred

lemma apply_flipA (i j k : ℤ) : flipA (i, j, k) = (i, -j, -k) := rfl
lemma apply_flipB (i j k : ℤ) : flipB (i, j, k) = (-i, j, -k) := rfl
lemma apply_flipC (i j k : ℤ) : flipC (i, j, k) = (-i, -j, k) := rfl

def actual (p : ℕ) : LaurentFrame (L p) :=
  ⟨m p (1, 0, 0), m p (-1, 0, 0), m p (0, 1, 0), m p (0, -1, 0), m p (0, 0, 1), m p (0, 0, -1),
    (1 - m p (0, 0, 1)) ^ (p - 2), (1 - m p (0, 0, -1)) ^ (p - 2)⟩

lemma pack_one (p : ℕ) {P Q R S : L p} (h : P = 1 ∧ Q = 0 ∧ R = 0 ∧ S = 0) :
    pack p P Q R S = 1 := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  simp [pack]

lemma unit_products (p : ℕ) [Fact p.Prime] :
    let v := actual p
    let u := pack p v.coeffP v.coeffQ v.coeffR v.coeffS
    let w := pack p v.invP v.invQ v.invR v.invS
    u * w = 1 ∧ w * u = 1 := by
  let v := actual p
  have hx : v.x * v.xi = 1 := by change m p _ * m p _ = 1; rw [m_mul]; rfl
  have hy : v.y * v.yi = 1 := by change m p _ * m p _ = 1; rw [m_mul]; rfl
  have hz : v.z * v.zi = 1 := by change m p _ * m p _ = 1; rw [m_mul]; rfl
  let _ : CharP (L p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (L p)).injective p
  have hh := murray_frobenius p v.z v.zi hz
  constructor
  · rw [pack_mul]
    apply pack_one
    simpa only [v, actual, invP, invQ, invR, invS, coeffP, coeffQ,
      coeffR, coeffS, invertYZ, invertXZ, invertXY, map_mul, map_add, map_sub,
      map_pow, map_one, map_neg, map_ofNat, twist_m, apply_flipA, apply_flipB, apply_flipC,
      neg_neg, neg_zero] using mul_inverse_coeffs v hx hy hz hh
  · rw [pack_mul]
    apply pack_one
    simpa only [v, actual, invP, invQ, invR, invS, coeffP, coeffQ,
      coeffR, coeffS, invertYZ, invertXZ, invertXY, map_mul, map_add, map_sub,
      map_pow, map_one, map_ofNat, twist_m, apply_flipA, apply_flipB, apply_flipC,
      neg_neg, neg_zero] using inverse_mul_coeffs v hx hy hz hh

theorem coord_injective : Function.Injective coord := by
  rintro ⟨i, j, k⟩ ⟨l, m, n⟩ h
  rw [coord_eq_word, coord_eq_word] at h
  have h' := word_injective h
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2.1)

theorem coord_separate (v w : ℤ × ℤ × ℤ) (e : PromislowGroup)
    (he : e = genA ∨ e = genB ∨ e = genC) : coord v * e ≠ coord w := by
  intro hh
  rw [coord_eq_word w] at hh
  rcases he with rfl | rfl | rfl
  · have h' : word (v.1, v.2.1, v.2.2, 1) = word (w.1, w.2.1, w.2.2, 0) := by
      simpa [word, coord, normal, rep] using hh
    exact (by decide : (1 : Fin 4) ≠ 0) (congrArg (fun p : Key => p.2.2.2) (word_injective h'))
  · have h' : word (v.1, v.2.1, v.2.2, 2) = word (w.1, w.2.1, w.2.2, 0) := by
      simpa [word, coord, normal, rep] using hh
    exact (by decide : (2 : Fin 4) ≠ 0) (congrArg (fun p : Key => p.2.2.2) (word_injective h'))
  · have h' : word (v.1, v.2.1, v.2.2, 3) = word (w.1, w.2.1, w.2.2, 0) := by
      simpa [word, coord, normal, rep, genC] using hh
    exact (by decide : (3 : Fin 4) ≠ 0) (congrArg (fun p : Key => p.2.2.2) (word_injective h'))

theorem coord_coeff (p : ℕ) [Fact p.Prime] (f : L p) (w) :
    (emb p f).coeff (coord w) = f.coeff w := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single v r =>
    rw [emb_single]
    simp [Finsupp.single_apply, coord_injective.eq_iff]

theorem other_coeff (p : ℕ) [Fact p.Prime] (f : L p) (w) (e : PromislowGroup)
    (he : e = genA ∨ e = genB ∨ e = genC) :
    (emb p f * MonoidAlgebra.of (ZMod p) PromislowGroup e).coeff (coord w) = 0 := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      hf, hg, zero_add]
  | single v r =>
    rw [emb_single, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
    simp [coord_separate v w e he]

theorem boundary_coeff (p n : ℕ) (i k : ℤ) (hi : i = 0 ∨ i = 1) (hk : k ≤ 0) :
    (((1 + m p (1, 0, 0)) * (1 + m p (0, 1, 0)) * (1 + m p (0, 0, 1)) *
      (1 - m p (0, 0, 1)) ^ n).coeff (i, 0, k)) = if k = 0 then 1 else 0 := by
  classical
  induction n generalizing k with
  | zero =>
    have hk1 : k ≠ 1 := by omega
    rcases hi with rfl | rfl <;> by_cases h : k = 0 <;>
      simp [h, m, AddMonoidAlgebra.one_def, add_mul, mul_add, Prod.mk_add_mk, Prod.zero_eq_mk,
        hk1, eq_comm]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply]
    have step (f : L p) : (f * m p (0, 0, 1)).coeff (i, 0, k) = f.coeff (i, 0, k - 1) := by
      simp [m, Prod.neg_mk, Prod.mk_add_mk, sub_eq_add_neg]
    rw [step]
    rw [ih k hk, ih (k - 1) (by omega), ite_eq_right (by omega : k - 1 ≠ 0), sub_zero]

theorem nontriv (p : ℕ) [Fact p.Prime] (Q R S : L p) :
    ¬ IsTrivialUnit (pack p ((1 + m p (1, 0, 0)) * (1 + m p (0, 1, 0)) * (1 + m p (0, 0, 1)) *
      (1 - m p (0, 0, 1)) ^ (p - 2)) Q R S) := by
  classical
  rintro ⟨c, g, h⟩
  have hloc (i : ℤ) (hi : i = 0 ∨ i = 1) : g = coord (i, 0, 0) := by
    by_contra hn
    have hh := congrArg (fun f : MonoidAlgebra (ZMod p) PromislowGroup =>
      f.coeff (coord (i, 0, 0))) h
    simp only [pack, MonoidAlgebra.coeff_add, Finsupp.add_apply, coord_coeff,
      other_coeff p Q _ genA (Or.inl rfl), other_coeff p R _ genB (Or.inr (Or.inl rfl)),
      other_coeff p S _ genC (Or.inr (Or.inr rfl)), add_zero,
      boundary_coeff p (p - 2) i 0 hi le_rfl, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, ite_eq_right hn] at hh
    exact one_ne_zero hh
  have bad := coord_injective ((hloc 0 (Or.inl rfl)).symm.trans (hloc 1 (Or.inr rfl)))
  exact (by decide : ((0, 0, 0) : ℤ × ℤ × ℤ) ≠ (1, 0, 0)) bad

theorem prime_unit (p : ℕ) [Fact p.Prime] :
    ∃ (u : (MonoidAlgebra (ZMod p) PromislowGroup)ˣ), ¬ IsTrivialUnit u.val := by
  let v := actual p
  obtain ⟨hu, hw⟩ := unit_products p
  exact ⟨⟨pack p v.coeffP v.coeffQ v.coeffR v.coeffS, pack p v.invP v.invQ v.invR v.invS, hu, hw⟩,
    nontriv p v.coeffQ v.coeffR v.coeffS⟩

end
end Murray
