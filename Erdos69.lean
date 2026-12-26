module
public import Mathlib.Data.Nat.Squarefree

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Choose
public import Mathlib.Analysis.SpecificLimits.Fibonacci
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Divisors

@[expose] public section


/-!
# Erdős Problem 69

A formalization of the determinant proof in C. M. Hong,
*Erdős Problem 69: A Short, Lean-Verified Proof by Exact Cancellation in a Determinant*.
The proof uses finite bounds in place of asymptotics. See README.md
for a comparison with the manuscript. The main results and the axiom
reports are at the end of this file.
-/

/-! ## 1. Lambert expansion, convergence and the integral tail recurrence -/

section
open Finset
namespace Erdos69
noncomputable section

def F (e : ℕ → ℤ) (n : ℕ) : ℤ := ∑ p ∈ n.primeFactors, e p
def lambert (e : ℕ → ℤ) : ℝ :=
  ∑' p : ℕ, if Nat.Prime p then (e p : ℝ) / (2^p - 1) else 0
def entry (e : ℕ → ℤ) (p n : ℕ) : ℝ :=
  if p ∈ n.primeFactors then (e p : ℝ) * (1/2:ℝ)^n else 0

theorem sum_row (e : ℕ → ℤ) (p : ℕ) :
    HasSum (entry e p) (if p.Prime then (e p : ℝ) / (2^p - 1) else 0) := by
  by_cases hp : p.Prime
  · rw [if_pos hp]
    let f : ℕ → ℕ := fun i => p * (i+1)
    have inj : Function.Injective f := by
      intro i j h
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hp.pos h)
    have hz : ∀ x ∉ Set.range f, entry e p x = 0 := by
      intro x hx
      apply if_neg
      intro h
      obtain ⟨_,⟨m,rfl⟩,h0⟩ := Nat.mem_primeFactors.mp h
      cases m with
      | zero => simp at h0
      | succ m => exact hx ⟨m,rfl⟩
    apply (inj.hasSum_iff hz).mp
    have hr : (1/2:ℝ)^p < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) hp.ne_zero
    have h := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left
      ((e p : ℝ) * (1/2:ℝ)^p)
    have eq : (e p : ℝ) / (2^p-1) =
        (e p : ℝ) * (1/2:ℝ)^p * (1-(1/2:ℝ)^p)⁻¹ := by
      have h2 : (1:ℝ) < 2^p := one_lt_pow₀ (by norm_num) hp.ne_zero
      rw [div_pow, one_pow]
      have h3 : (2:ℝ)^p - 1 ≠ 0 := by linarith
      field_simp
    rw [eq]
    refine h.congr_fun ?_
    intro i
    have hm : p ∈ (f i).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right _ _, Nat.mul_ne_zero hp.ne_zero (Nat.succ_ne_zero i)⟩
    simp only [Function.comp_apply,entry,if_pos hm,f,pow_mul,pow_succ]
    ring
  · have hz : entry e p = fun _ => 0 := by funext n; simp [entry,Nat.mem_primeFactors,hp]
    rw [hz, if_neg hp]; exact hasSum_zero

theorem sum_col (e : ℕ → ℤ) (n : ℕ) :
    (∑' p, entry e p n) = (F e n : ℝ) * (1/2:ℝ)^n := by
  rw [tsum_eq_sum (f := fun p => entry e p n) (s := n.primeFactors) (fun p hp => if_neg hp)]
  simp only [F, Int.cast_sum, sum_mul]
  exact sum_congr rfl (fun p hp => if_pos hp)

theorem entry_summable (e : ℕ → ℤ) (he : ∀ p, p.Prime → |e p| = 1) :
    Summable (Function.uncurry (entry e)) := by
  let u : ℕ → ℤ := fun _ => 1
  have hu : Summable (Function.uncurry (entry u)) := by
    apply (summable_prod_of_nonneg (fun a => by
      simp only [Function.uncurry, entry,u,Pi.zero_apply]; split <;> positivity)).mpr
    refine ⟨fun p => (sum_row u p).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
      ((summable_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).mul_left 2)
    · dsimp [Function.uncurry]
      rw [(sum_row u p).tsum_eq]
      split
      · rename_i hp
        have hh : (1:ℝ) < 2^p := one_lt_pow₀ (by norm_num) hp.ne_zero
        simp only [u, Int.cast_one]
        exact div_nonneg zero_le_one (by linarith)
      · exact le_rfl
    · dsimp [Function.uncurry]
      rw [(sum_row u p).tsum_eq]
      split
      · rename_i hp
        have hh : (2:ℝ) ≤ 2^p := by
          simpa using pow_le_pow_right₀ (a:=(2:ℝ)) (by norm_num) hp.pos
        have hh' : 0 < (2:ℝ)^p - 1 := by linarith
        simp only [u, Int.cast_one, div_pow, one_pow]
        field_simp
        linarith
      · positivity
  have h : Summable (Function.uncurry (entry e)) := by
    apply Summable.of_norm_bounded hu
    rintro ⟨p,n⟩
    simp only [Function.uncurry,entry,u]
    split
    · rename_i hm
      rw [Real.norm_eq_abs, abs_mul, ← Int.cast_abs, he p (Nat.mem_primeFactors.mp hm).1,
        abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^n)]
    · simp
  exact h

theorem prime_sum (e : ℕ → ℤ) (he : ∀ p, p.Prime → |e p| = 1) :
    HasSum (fun p : ℕ => if p.Prime then (e p : ℝ) / (2^p - 1) else 0) (lambert e) := by
  have hs := (entry_summable e he).prod
  have eq (p : ℕ) := (sum_row e p).tsum_eq
  simp only [Function.uncurry,eq] at hs
  exact hs.hasSum

theorem lambert_series (e : ℕ → ℤ) (he : ∀ p, p.Prime → |e p| = 1) :
    HasSum (fun n => (F e n : ℝ) * (1/2:ℝ)^n) (lambert e) := by
  have h := entry_summable e he
  have hc := h.prod_symm.prod.hasSum
  simp only [Function.uncurry, Prod.swap_prod_mk, sum_col] at hc
  convert hc using 1
  unfold lambert
  simpa only [show ∀ p, (∑' n, entry e p n) = _ from fun p => (sum_row e p).tsum_eq, sum_col] using h.tsum_comm.symm

def tail (e : ℕ → ℤ) (m : ℕ) : ℝ :=
  ∑' j : ℕ, (F e (m+j) : ℝ) * (1/2:ℝ)^(j+1)

theorem tail_summable (e : ℕ → ℤ) (he : ∀ p, p.Prime → |e p| = 1) (m : ℕ) :
    Summable (fun j => (F e (m+j) : ℝ) * (1/2:ℝ)^(j+1)) := by
  have hh := (lambert_series e he).summable.comp_injective (i:=fun j => m+j) (fun _ _ h => Nat.add_left_cancel h)
  convert hh.mul_left ((2:ℝ)^m/2) using 1
  funext j
  simp only [Function.comp_apply,pow_add,div_pow,one_pow]
  field_simp

theorem tail_step (e : ℕ → ℤ) (he : ∀ p, p.Prime → |e p| = 1) (m : ℕ) :
    2 * tail e m = F e m + tail e (m+1) := by
  unfold tail
  rw [(tail_summable e he m).tsum_eq_zero_add, mul_add]
  congr 1
  · simp; ring
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [show m+(j+1) = m+1+j by omega, pow_succ _ (j+1)]
    ring

theorem first_tail (e : ℕ → ℤ) (he : ∀ p, p.Prime → |e p| = 1) :
    tail e 1 = lambert e := by
  have h := (lambert_series e he)
  rw [← h.tsum_eq,h.summable.tsum_eq_zero_add,show F e 0 = 0 by simp [F],
    Int.cast_zero,zero_mul,zero_add]
  exact tsum_congr fun j => by rw [Nat.add_comm 1]

theorem integer_tails (e : ℕ → ℤ) (he : ∀ p, p.Prime → |e p| = 1)
    (hr : ¬ Irrational (lambert e)) :
    ∃ q : ℤ, 0 < q ∧ ∃ U : ℕ → ℤ,
      (∀ m, 0 < m → (U m : ℝ) = q * tail e m) ∧
      (∀ m, 0 < m → U (m+1) = 2 * U m - q * F e m) := by
  rw [irrational_iff_ne_rational] at hr
  push Not at hr
  obtain ⟨a,b,hb,h⟩ := hr
  have h0 : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have base : (↑(a*b) : ℝ) = (↑(b*b) : ℝ) * tail e 1 := by
    rw [first_tail e he,h]
    push_cast
    field_simp
  let q := b*b
  have hi : ∀ m, 0 < m → ∃ z : ℤ, (z:ℝ) = (q:ℝ) * tail e m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨a*b, base⟩
    | succ m hm ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨2*z-q*F e m, ?_⟩
      push_cast
      rw [hz]
      linear_combination (q:ℝ) * tail_step e he m
  choose! U hu using hi
  refine ⟨q, mul_self_pos.mpr hb, U, hu, ?_⟩
  intro m hm
  apply Int.cast_injective (α:=ℝ)
  push_cast
  rw [hu m hm, hu (m+1) (by omega)]
  linear_combination -(q:ℝ) * tail_step e he m

theorem backward (e U : ℕ → ℤ) (q : ℤ)
    (hu : ∀ m, 0 < m → U (m+1) = 2 * U m - q * F e m)
    (K m : ℕ) (hm : K < m) :
    U m = 2^K * U (m-K) - q * ∑ h ∈ range K, 2^h * F e (m-(h+1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih (by omega), sum_range_succ, pow_succ]
    have eq : U (m-K) = 2 * U (m-(K+1)) - q * F e (m-(K+1)) := by
      simpa only [show m-(K+1)+1=m-K by omega] using hu (m-(K+1)) (by omega)
    rw [eq]; ring

theorem F_add (e : ℕ → ℤ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : Nat.Coprime a b) : F e (a*b) = F e a + F e b := by
  unfold F
  rw [Nat.primeFactors_mul ha hb, Finset.sum_union hc.disjoint_primeFactors]
end
end Erdos69
end

/-! ## 2. Divisibility, size and nonsingularity of the determinant -/

section
open Matrix Finset
namespace Erdos69
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem det_divisible (A : Matrix ι κ ℤ) (B : Matrix κ ι ℤ)
    (E : Matrix ι ι ℤ) (z : ℤ) (hz : z ≠ 0) (hs : Fintype.card κ ≤ Fintype.card ι) :
    z ^ (Fintype.card ι - Fintype.card κ) ∣ (A * B + z • E).det := by
  have h :
      fromBlocks (1 : Matrix κ κ ℤ) (-B) A (z • E) *
        fromBlocks (z • (1 : Matrix κ κ ℤ)) (0 : Matrix κ ι ℤ) (0 : Matrix ι κ ℤ) 1 =
      fromBlocks (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ) (0 : Matrix ι κ ℤ)
        (z • (1 : Matrix ι ι ℤ)) * fromBlocks (z • (1 : Matrix κ κ ℤ)) (-B) A E := by
    simp only [fromBlocks_multiply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, smul_zero]
  have hd := congrArg Matrix.det h
  rw [det_mul, det_mul, det_fromBlocks_one₁₁, Matrix.mul_neg, sub_neg_eq_add,
      det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_smul, det_smul,
      det_one, det_one, mul_one, mul_one, mul_one, one_mul, add_comm] at hd
  refine ⟨(fromBlocks (z • (1 : Matrix κ κ ℤ)) (-B) A E).det, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero (Fintype.card κ) hz)
  rw [hd, mul_right_comm (z ^ (_ - _)), ← pow_add, Nat.sub_add_cancel hs]

theorem det_bound (V : Matrix ι ι ℤ) :
    |V.det| ≤ ∏ j, ∑ i, |V i j| := by
  classical
  let f : (ι → ι) → ℤ := fun g => ∏ i, |V (g i) i|
  let e : Equiv.Perm ι → (ι → ι) := fun σ => σ
  have inj : Function.Injective e := by
    intro a b hab
    exact Equiv.ext (congrFun hab)
  rw [Matrix.det_apply', Fintype.prod_sum (fun j i => |V i j|)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ σ : Equiv.Perm ι, f (e σ) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [abs_mul]
      have ha : |((↑(Equiv.Perm.sign σ) : ℤ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      simp only [Int.cast_id, ha, one_mul]
      exact map_prod (absHom : ℤ →*₀ ℤ) _ _
    _ = ∑ g ∈ univ.image e, f g := (Finset.sum_image inj.injOn).symm
    _ ≤ ∑ g, f g := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)

theorem column_estimate (V : Matrix ι ι ℤ) (c : ℤ) (j : ι)
    (h : 2 * ∑ i, |V i j - (if i = j then c else 0)| < |c|) :
    (∑ i ∈ univ.erase j, |V i j|) < |V j j| ∧ (∑ i, |V i j|) < 2 * |c| := by
  rw [← sum_erase_add _ _ (mem_univ j), if_pos rfl] at h
  have eq : (∑ i ∈ univ.erase j, |V i j - (if i = j then c else 0)|) =
      ∑ i ∈ univ.erase j, |V i j| := by
    apply sum_congr rfl
    intro i hi
    simp [(mem_erase.mp hi).1]
  rw [eq] at h
  rw [← sum_erase_add _ _ (mem_univ j)]
  have hn : 0 ≤ ∑ i ∈ univ.erase j, |V i j| := sum_nonneg (fun _ _ => abs_nonneg _)
  have hl := abs_sub_abs_le_abs_sub (V j j) c
  have hr := abs_sub_abs_le_abs_sub c (V j j)
  rw [abs_sub_comm c] at hr
  constructor <;> linarith [abs_nonneg (V j j - c)]

theorem impossible_matrix (V : Matrix ι ι ℤ) (A : Matrix ι κ ℤ) (B : Matrix κ ι ℤ)
    (E : Matrix ι ι ℤ) (K : ℕ) (c : ℤ)
    (hs : Fintype.card κ ≤ Fintype.card ι)
    (fac : V = A * B + (2:ℤ)^K • E)
    (hcol : ∀ j, 2 * ∑ i, |V i j - (if i = j then c else 0)| < |c|)
    (hg : (2 * |c|)^Fintype.card ι < (2:ℤ)^(K * (Fintype.card ι - Fintype.card κ))) :
    False := by
  have hd := det_divisible A B E ((2:ℤ)^K) (by positivity) hs
  rw [← fac, ← pow_mul] at hd
  have hne : V.det ≠ 0 := by
    intro h
    have he : (V.map (fun x => (x:ℝ))).det = 0 := by
      rw [← Int.cast_det, h, Int.cast_zero]
    refine (det_ne_zero_of_sum_col_lt_diag ?_) he
    intro j
    simp only [Matrix.map_apply, Real.norm_eq_abs]
    exact_mod_cast (column_estimate V c j (hcol j)).1
  have aux : V.det ∣ |V.det| := by
    rcases le_total 0 V.det with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact ⟨-1, by ring⟩
  have low := Int.le_of_dvd (abs_pos.mpr hne) (hd.trans aux)
  have hi : |V.det| ≤ (2 * |c|)^Fintype.card ι := by
    refine (det_bound V).trans ?_
    rw [← Finset.card_univ (α := ι), ← prod_const]
    exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      fun j _ => (column_estimate V c j (hcol j)).2.le
  exact (not_lt.mpr (low.trans hi)) hg
end Erdos69
end

/-! ## 3. Backward projections give a factorization modulo a power of two -/

section
open Finset Matrix
namespace Erdos69
noncomputable section
variable {ι : Type} [Fintype ι]
def label (A x : ℕ) := 1 + A*x
def proj (x r : ι → ℕ) (h : ℕ) (i : ι) : ℤ := (r i : ℤ) - (h:ℤ) * x i
def images (x r : ι → ℕ) (h : ℕ) := univ.image (proj x r h)
abbrev Generators (x r : ι → ℕ) (K : ℕ) :=
  Option (Σ h : Fin K, ↥(images x r (h.val+1)))

def cost (x r : ι → ℕ) (K : ℕ) : ℕ :=
  (∑ h ∈ range K, (images x r (h+1)).card) + 1

theorem gen_count (x r : ι → ℕ) (K : ℕ) :
    Fintype.card (Generators x r K) = cost x r K := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_coe,cost]
  rw [Fin.sum_univ_eq_sum_range (fun h => (images x r (h+1)).card)]

structure Aligned (K A : ℕ) (x r : ι → ℕ) (n : ℕ) (m : ι → ℕ) : Prop where
  high : ∀ i, K < m i
  label_dvd : ∀ i, label A (x i) ∣ m i
  align : ∀ i, label A (x i) * m i = n + A * r i

theorem coprime_back {K A x m h : ℕ} (hA : K.factorial ∣ A)
    (hm : K < m) (hd : label A x ∣ m) (hh : h < K) :
    Nat.Coprime (label A x) (m-(h+1)) := by
  have hc : Nat.Coprime (label A x) (h+1) := by
    have hdv := (Nat.dvd_factorial (by omega : 0 < h+1) hh).trans hA
    exact (Nat.coprime_add_iff_left (hdv.trans (dvd_mul_right A x))).mpr
      (Nat.coprime_one_right _ ) |>.symm
  apply Nat.coprime_of_dvd
  intro p hp hp1 hp2
  have hm' := hp1.trans hd
  have h3 := Nat.dvd_sub hm' hp2
  rw [show m-(m-(h+1)) = h+1 by omega] at h3
  exact hp.not_dvd_one (by simpa [hc.gcd_eq_one] using Nat.dvd_gcd hp1 h3)

def common (e : ℕ → ℤ) (n A h : ℕ) (t : ℤ) : ℤ :=
  F e ((n:ℤ) - (h+1:ℕ) + A*t).toNat

omit [Fintype ι] in
theorem align_values {A K : ℕ} {x r : ι → ℕ} {n : ℕ} {m : ι → ℕ}
    (e : ℕ → ℤ) (ha : K.factorial ∣ A) (h : Aligned K A x r n m)
    (i : ι) {j : ℕ} (hj : j < K) :
    F e (m i-(j+1)) = common e n A j (proj x r (j+1) i) - F e (label A (x i)) := by
  have hmi := h.high i
  have eq : (n:ℤ) - (j+1:ℕ) + A*proj x r (j+1) i =
      ((label A (x i) * (m i - (j+1)) : ℕ) : ℤ) := by
    have eq' := h.align i
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    have ec : (label A (x i) : ℤ) * m i = (n:ℤ) + A * r i := by exact_mod_cast eq'
    rw [mul_sub,ec]
    simp only [label, proj, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    ring
  unfold common
  rw [eq,Int.toNat_natCast,F_add e (by unfold label; omega) (by omega)
    (coprime_back ha hmi (h.label_dvd i) hj)]
  ring

def generatorMatrix (e : ℕ → ℤ) (A K : ℕ) (x r : ι → ℕ) :
    Matrix ι (Generators x r K) ℤ :=
  Matrix.of fun i g => match g with
    | none => F e (label A (x i))
    | some ⟨h,t⟩ => if proj x r (h.val+1) i = t.val then 1 else 0

def coordinates (e : ℕ → ℤ) (q : ℤ) (A K : ℕ) (x r : ι → ℕ) (n : ι → ℕ) :
    Matrix (Generators x r K) ι ℤ :=
  Matrix.of fun g y => match g with
    | none => q * ∑ j ∈ range K, (2:ℤ)^j
    | some ⟨h,t⟩ => -q * 2^h.val * common e (n y) A h.val t.val

theorem matrix_factor (e U : ℕ → ℤ) (q : ℤ) (A K : ℕ) (x r n : ι → ℕ)
    (m : ι → ι → ℕ) (ha : K.factorial ∣ A)
    (hu : ∀ m, 0 < m → U (m+1) = 2 * U m - q * F e m)
    (h : ∀ y, Aligned K A x r (n y) (m y)) :
    Matrix.of (fun i y => U (m y i)) =
      generatorMatrix e A K x r * coordinates e q A K x r n +
      (2:ℤ)^K • Matrix.of (fun i y => U (m y i-K)) := by
  ext i y
  rw [Matrix.of_apply,backward e U q hu K _ ((h y).high i), Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_option,
    Fintype.sum_sigma]
  have site (j : Fin K) :
      (∑ t : ↥(images x r (j.val+1)), generatorMatrix e A K x r i (some ⟨j,t⟩) *
          coordinates e q A K x r n (some ⟨j,t⟩) y) =
      -q * 2^j.val * (F e (m y i-(j.val+1)) + F e (label A (x i))) := by
    let t0 : ↥(images x r (j.val+1)) :=
      ⟨proj x r (j.val+1) i,mem_image_of_mem _ (mem_univ _)⟩
    rw [Finset.sum_eq_single t0]
    · simp [generatorMatrix,coordinates,t0,align_values e ha (h y) i j.isLt]
    · intro t _ ht
      have ne : proj x r (j.val+1) i ≠ t.val := fun h' => ht (Subtype.ext h'.symm)
      simp [generatorMatrix, ne]
    · simp
  simp_rw [site]
  rw [Fin.sum_univ_eq_sum_range (fun j => -q * 2^j *
    (F e (m y i-(j+1)) + F e (label A (x i))))]
  simp only [generatorMatrix,coordinates,Matrix.of_apply]
  simp_rw [mul_add, sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  ring
end
end Erdos69
end

/-! ## 4. Reduction to finite column certificates -/

section
open Finset Matrix
namespace Erdos69
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def err (e : ℕ → ℤ) (a : ℤ) (y : ι) (m : ι → ℕ) : ℝ :=
  ∑ i, |tail e (m i) - if i = y then (a:ℝ) else 0|

/-- No rationality assumption occurs in the analytic input. -/
structure Certificate (e : ℕ → ℤ) (q : ℤ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  K : ℕ
  A : ℕ
  x : ι → ℕ
  r : ι → ℕ
  factor : K.factorial ∣ A
  a : ℤ
  compression : cost x r K ≤ Fintype.card ι
  size : (2 * |q*a|)^Fintype.card ι < (2:ℤ)^(K * (Fintype.card ι - cost x r K))
  samples : ℕ
  n : ι → Fin samples → ℕ
  m : ι → Fin samples → ι → ℕ
  alignment : ∀ y u, Aligned K A x r (n y u) (m y u)
  moment : ∀ y, ∑ u, 2 * err e a y (m y u) < ∑ _u : Fin samples, |(a:ℝ)|

theorem reject (e : ℕ → ℤ) (q : ℤ) (hq : 0 < q)
    (U : ℕ → ℤ) (hu : ∀ m, 0 < m → (U m : ℝ) = q * tail e m)
    (hrec : ∀ m, 0 < m → U (m+1) = 2 * U m - q * F e m)
    (c : Certificate e q ι) : False := by
  classical
  have sel (y : ι) : ∃ u, 2 * err e c.a y (c.m y u) < |(c.a:ℝ)| := by
    obtain ⟨u,_,hh⟩ := exists_lt_of_sum_lt (c.moment y)
    exact ⟨u,hh⟩
  choose u h using sel
  let m := fun y => c.m y (u y)
  let n := fun y => c.n y (u y)
  have hal : ∀ y, Aligned c.K c.A c.x c.r (n y) (m y) := fun y => c.alignment y (u y)
  have hf := matrix_factor e U q c.A c.K c.x c.r n m c.factor hrec hal
  refine impossible_matrix _ _ _ _ c.K (q*c.a) ?_ hf ?_ ?_
  · rw [gen_count]; exact c.compression
  · intro y
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have hc := mul_lt_mul_of_pos_left (h y) hq'
    change (q:ℝ) * (2 * ∑ i, |tail e (m y i) - if i = y then (c.a:ℝ) else 0|) < _ at hc
    rw [mul_left_comm, Finset.mul_sum, ← abs_of_pos hq'] at hc
    have hc' : (2:ℝ) * ∑ i, |(U (m y i):ℝ) - if i = y then (↑q:ℝ)*c.a else 0| <
        |(q:ℝ)*c.a| := by
      rw [abs_mul]
      refine lt_of_eq_of_lt ?_ hc
      congr 1
      apply sum_congr rfl
      intro i _
      have hm := (hal y).high i
      rw [hu _ (by omega), ← abs_mul, mul_sub, mul_ite, mul_zero]
    simp only [Matrix.of_apply]
    exact_mod_cast hc'
  · rw [gen_count]; exact c.size

theorem irrational_of_certificates (e : ℕ → ℤ) (he : ∀ p, p.Prime → |e p| = 1)
    (supply : ∀ q : ℤ, 0 < q → ∃ N : ℕ, Nonempty (Certificate e q (Fin N))) :
    Irrational (lambert e) := by
  by_contra hr
  obtain ⟨q,hq,U,hu,hrec⟩ := integer_tails e he hr
  obtain ⟨N,⟨c⟩⟩ := supply q hq
  exact reject e q hq U hu hrec c
end
end Erdos69
end

/-! ## 5. Simultaneous congruences and isolation of the planted primes -/

section
open Finset
namespace Erdos69
variable {N : ℕ}

theorem labels_coprime {i j A N : ℕ} (ha : N.factorial ∣ A) (hi : i < j) (hj : j < N) :
    (label A i).Coprime (label A j) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have np : ¬p ∣ A := by
    intro hx
    have h3 : p ∣ 1 := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hx i)).mpr h1
    exact hp.not_dvd_one h3
  have h3 : p ∣ A*(j-i) := by
    rw [Nat.mul_sub,← Nat.add_sub_add_left 1 (A*j) (A*i)]
    exact Nat.dvd_sub h2 h1
  exact np (((hp.dvd_mul.mp h3).resolve_left np).trans
    ((Nat.dvd_factorial (by omega : 0 < j-i) (by omega : j-i ≤ N)).trans ha))

theorem negative_residue (M b : ℕ) (hm : 0 < M) :
    ∃ a, M ∣ a + b := by
  refine ⟨M*b-b, ?_⟩
  rw [Nat.sub_add_cancel (by nlinarith : b ≤ M*b)]
  exact dvd_mul_right _ _

def moduli (A : ℕ) (i : Fin N) : ℕ := (label A i.val)^2

theorem alignment_crt (A P : ℕ) (r : Fin N → ℕ) (y : Fin N)
    (ha : N.factorial ∣ A) (hp : 0 < P)
    (hcp : ∀ i : Fin N, (label A i.val).Coprime P) :
    let W := (∏ i : Fin N, moduli A i) * P
    ∃ n₀ < W, ∀ u : ℕ, (∀ i : Fin N, moduli A i ∣ W*u+n₀+A*r i) ∧
      P ∣ W*u+n₀+A*r y := by
  let W' := ∏ i : Fin N, moduli A i
  let W := W' * P
  have pos (i : Fin N) : 0 < moduli A i := by unfold moduli label; positivity
  have pw : 0 < W := Nat.mul_pos (prod_pos fun i _ => pos i) hp
  have co : (↑(univ : Finset (Fin N)) : Set (Fin N)).Pairwise
      (Function.onFun Nat.Coprime (moduli A)) := by
    intro i _ j _ hij
    change Nat.Coprime ((label A i.val)^2) ((label A j.val)^2)
    apply Nat.Coprime.pow
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => hij (Fin.ext he)) with h|h
    · exact labels_coprime ha h j.isLt
    · exact (labels_coprime ha h i.isLt).symm
  choose a h using fun i : Fin N => negative_residue (moduli A i) (A*r i) (pos i)
  obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset a (moduli A) univ
    (fun i _ => (pos i).ne') co
  have cp : W'.Coprime P :=
    Nat.coprime_prod_left_iff.mpr fun i _ => (hcp i).pow_left 2
  obtain ⟨d,hd⟩ := negative_residue P (A*r y) hp
  obtain ⟨n,h1,h2⟩ := Nat.chineseRemainder cp b d
  refine ⟨n%W, Nat.mod_lt _ pw, fun u => ?_⟩
  have hc : W*u + n%W ≡ n [MOD W] :=
    Nat.ModEq.modulus_mul_add.trans (by show n%W%W=n%W; rw [Nat.mod_mod])
  constructor
  · intro i
    have di : moduli A i ∣ W' := dvd_prod_of_mem _ (mem_univ _)
    have h3 := ((hc.of_dvd (dvd_mul_right W' P)).trans h1).of_dvd di
    exact (((h3.trans (hb i (mem_univ i))).add_right (A*r i)).dvd_iff (dvd_refl _)).mpr (h i)
  · exact ((((hc.of_dvd (dvd_mul_left P W')).trans h2).add_right (A*r y)).dvd_iff
      (dvd_refl _)).mpr hd

def positions (A : ℕ) (r : Fin N → ℕ) (n : ℕ) (i : Fin N) :=
  (n + A * r i) / label A i.val

theorem aligned_of_residues {A K n : ℕ} (r : Fin N → ℕ)
    (h : ∀ i : Fin N, moduli A i ∣ n + A*r i)
    (high : ∀ i : Fin N, (K+1)*label A i.val ≤ n) :
    Aligned K A Fin.val r n (positions A r n) := by
  have hd (i : Fin N) : label A i.val ∣ n + A*r i :=
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (h i)
  have pos (i : Fin N) : 0 < label A i.val := by unfold label; omega
  have eq (i : Fin N) : label A i.val * positions A r n i = n + A*r i :=
    Nat.mul_div_cancel' (hd i)
  refine ⟨fun i => ?_, fun i => ?_,eq⟩
  · exact (Nat.le_div_iff_mul_le (pos i)).mpr ((high i).trans (Nat.le_add_right _ _))
  · apply Nat.dvd_of_mul_dvd_mul_left (pos i)
    rw [eq, ← pow_two]
    exact h i

theorem planted_hits {A K n p : ℕ} {r : Fin N → ℕ} {m : Fin N → ℕ}
    (ha : K < A) (hr : Function.Injective r) (al : Aligned K A Fin.val r n m)
    (y : Fin N) (hp : p.Prime) (plant : p ∣ n + A * r y)
    (big : ∀ i : Fin N, A*r i + K*label A i.val < p)
    (avoid : ∀ i : Fin N, label A i.val < p)
    (i : Fin N) (j : ℕ) (hj : j ≤ K) :
    p ∣ m i + j ↔ i = y ∧ j = 0 := by
  have he : label A i.val * (m i + j) = n + (A*r i + j*label A i.val) := by
    rw [mul_add,al.align]; ring
  constructor
  · intro hit
    have hd := dvd_mul_of_dvd_right hit (label A i.val)
    rw [he] at hd
    have hm := Nat.ModEq.add_left_cancel (Nat.ModEq.refl n)
      ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr plant).symm)
    have heq := hm.eq_of_lt_of_lt
      (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _) (big i))
      (lt_of_le_of_lt (Nat.le_add_right _ _) (big y))
    have heq' : j + A*(r i + j*i.val) = A*r y := by
      unfold label at heq
      rw [← heq]; ring
    have hdiv : A ∣ j := (Nat.dvd_add_iff_left (dvd_mul_right A (r i + j*i.val))).mpr
      (heq'.symm ▸ dvd_mul_right A (r y))
    have hj0 : j = 0 := by
      by_contra hn
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
      omega
    rw [hj0,zero_mul,add_zero] at heq
    exact ⟨hr (Nat.eq_of_mul_eq_mul_left (by omega : 0 < A) heq),hj0⟩
  · rintro ⟨rfl,rfl⟩
    rw [add_zero]
    rw [← al.align i] at plant
    exact (hp.dvd_mul.mp plant).resolve_left fun d =>
      (Nat.not_le.mpr (avoid i)) (Nat.le_of_dvd (by unfold label; omega) d)
end Erdos69
end

/-! ## 6. Coordinatewise inversion and the projection count -/

section
open Finset
namespace Erdos69
noncomputable section

theorem local_count {E : Type} [Field E] [Fintype E] [DecidableEq E] (a : E) (ha : a ≠ 0) :
    2 * (univ.image (fun z : E => z⁻¹ - a*z)).card ≤ Fintype.card E + 3 := by
  let f := fun z : E => z⁻¹ - a*z
  let bad := univ.filter (fun z : E => z = 0 ∨ a*z^2 = -1)
  have tiny : bad.card ≤ 3 := by
    by_cases h : ∃ w : E, a*w^2 = -1
    · obtain ⟨w,hw⟩ := h
      have sub : bad ⊆ insert 0 {w, -w} := by
        intro z hz
        rcases (mem_filter.mp hz).2 with h0 | h1
        · exact mem_insert.mpr (.inl h0)
        · have hz2 := mul_left_cancel₀ ha (h1.trans hw.symm)
          simp only [mem_insert,mem_singleton]
          exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp hz2)
      exact (card_le_card sub).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right card_le_two 1))
    · have sub : bad ⊆ {0} := by
        intro z hz
        exact mem_singleton.mpr ((mem_filter.mp hz).2.resolve_right fun he => h ⟨z,he⟩)
      exact (card_le_card sub).trans (by simp)
  let s := univ.image f
  have pair (y : E) (hy : y ∈ s) :
      2 ≤ #(univ.filter fun z => f z = y) + #(bad.filter fun z => f z = y) := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    have hz : z ∈ univ.filter (fun x => f x = f z) := by simp
    by_cases hb : z ∈ bad
    · exact Nat.add_le_add (card_pos.mpr ⟨z,hz⟩)
        (card_pos (s:=bad.filter (fun x => f x = f z)) |>.mpr ⟨z,mem_filter.mpr ⟨hb,rfl⟩⟩)
    · have h0 : z ≠ 0 := fun he => hb (mem_filter.mpr ⟨mem_univ _,.inl he⟩)
      let w := -(a*z)⁻¹
      have hw : w ≠ z := by
        intro he
        apply hb
        refine mem_filter.mpr ⟨mem_univ _,.inr ?_⟩
        have he' : w*(a*z) = -1 := by
          dsimp [w]; rw [neg_mul,inv_mul_cancel₀ (mul_ne_zero ha h0)]
        rw [he] at he'
        linear_combination he'
      have hf : f w = f z := by
        unfold f w
        rw [inv_neg,inv_inv]
        field_simp
        ring
      have h2 : 1 < #(univ.filter fun x => f x = f z) :=
        one_lt_card.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hf⟩,z,hz,hw⟩
      omega
  have h := sum_le_sum pair
  rw [sum_const,smul_eq_mul,mul_comm, sum_add_distrib, ← Finset.card_eq_sum_card_image,
      sum_card_fiberwise_eq_card_filter,card_univ] at h
  exact h.trans (Nat.add_le_add_left ((card_filter_le _ _).trans tiny) _)

variable {t : ℕ} (p : Fin t → ℕ) [hp : ∀ i, Fact (p i).Prime]
def modulus := ∏ i, p i

def residue (x : Fin (modulus p)) (i : Fin t) : ZMod (p i) := ↑x.val

theorem residue_bijective (hi : Function.Injective p) :
    Function.Bijective (residue p) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro z
    have co : (↑(univ : Finset (Fin t)) : Set (Fin t)).Pairwise
        (Function.onFun Nat.Coprime p) := by
      intro i _ j _ h
      exact (Nat.coprime_primes (hp i).out (hp j).out).mpr (hi.ne h)
    obtain ⟨n,hn⟩ := Nat.chineseRemainderOfFinset (fun i => (z i).val)
      p univ (fun i _ => (hp i).out.ne_zero) co
    have pos : 0 < modulus p := prod_pos fun i _ => (hp i).out.pos
    refine ⟨⟨n%modulus p, Nat.mod_lt _ pos⟩, ?_⟩
    funext i
    change ((n%modulus p : ℕ) : ZMod (p i)) = z i
    have he : n%modulus p ≡ (z i).val [MOD p i] := by
      show n%modulus p%p i = (z i).val%p i
      rw [Nat.mod_mod_of_dvd n (show p i ∣ modulus p from dvd_prod_of_mem _ (mem_univ i))]
      exact hn i (mem_univ i)
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr he).trans (ZMod.natCast_zmod_val _)
  · rw [Fintype.card_fin]; simp [Fintype.card_pi,ZMod.card,modulus]

def invertRows (hi : Function.Injective p) : Equiv.Perm (Fin (modulus p)) :=
  let e := Equiv.ofBijective _ (residue_bijective p hi)
  e.trans ((Equiv.inv _).trans e.symm)

theorem inv_eq (hi : Function.Injective p) (x : Fin (modulus p)) (i : Fin t) :
    ((invertRows p hi x).val : ZMod (p i)) = (x.val : ZMod (p i))⁻¹ := by
  let e := Equiv.ofBijective _ (residue_bijective p hi)
  exact congrFun (e.apply_symm_apply ((e x)⁻¹)) i

theorem projection_bound (hi : Function.Injective p) (h : ℕ) (hh : 0 < h)
    (hsmall : ∀ i, h < p i) :
    (images Fin.val (fun x => (invertRows p hi x).val) h).card ≤
      (h+1) * ∏ i, ((p i + 3)/2) := by
  classical
  let N := modulus p
  have np : 0 < N := prod_pos fun i _ => (hp i).out.pos
  have nz : (0:ℤ) < N := by exact_mod_cast np
  let r := fun x => (invertRows p hi x).val
  let part : (i : Fin t) → Finset (ZMod (p i)) := fun i =>
    univ.image (fun z : ZMod (p i) => z⁻¹ - (h:ZMod (p i))*z)
  have loc (i : Fin t) : (part i).card ≤ (p i + 3) / 2 := by
    have ne : (h:ZMod (p i)) ≠ 0 :=
      fun he => (not_le.mpr (hsmall i)) (Nat.le_of_dvd hh ((ZMod.natCast_eq_zero_iff ..).mp he))
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [mul_comm]
    simpa only [ZMod.card,part] using local_count _ ne
  let idx : ℤ → Fin (modulus p) := fun z =>
    ⟨(z%N).toNat, by
      have h1 := Int.emod_lt_of_pos z nz
      change (z%(N:ℤ)).toNat < N
      omega⟩
  have ex (z : ℤ) : ((idx z).val : ℤ) = z%N :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ nz.ne')
  have coord (z : ℤ) (i : Fin t) : residue p (idx z) i = (z : ZMod (p i)) := by
    have hd : (p i:ℤ) ∣ (N:ℤ) := by
      exact_mod_cast (show p i ∣ N from dvd_prod_of_mem p (mem_univ i))
    have hmod : (z % N) ≡ z [ZMOD (p i : ℤ)] := by
      apply Int.ModEq.of_dvd hd
      show z%N%N=z%N
      rw [Int.emod_emod]
    rw [← ex] at hmod
    simpa only [Int.cast_natCast,residue] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
  let code := fun z : ℤ => (z / N, residue p (idx z))
  have inj : Function.Injective code := by
    intro z w hw
    have h1 : z / N = w / N := congrArg Prod.fst hw
    have h2 : idx z = idx w := (residue_bijective p hi).1 (congrArg Prod.snd hw)
    have h3 : z%N = w%N := by rw [← ex, ← ex,h2]
    have h4 := Int.emod_add_mul_ediv z (N:ℤ)
    rw [h1,h3,Int.emod_add_mul_ediv] at h4
    exact h4.symm
  let target := Icc (-(h:ℤ)) 0 ×ˢ Fintype.piFinset part
  have sub : (images Fin.val r h).image code ⊆ target := by
    intro c hc
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    apply mem_product.mpr
    constructor
    · apply mem_Icc.mpr
      have xx : (x.val:ℤ) < N := by exact_mod_cast x.isLt
      have rx : (r x:ℤ) < N := by exact_mod_cast (invertRows p hi x).isLt
      change -(h:ℤ) ≤ ((r x:ℤ)-h*x.val)/N ∧ ((r x:ℤ)-h*x.val)/N ≤ 0
      constructor
      · rw [Int.le_ediv_iff_mul_le nz]
        nlinarith [mul_le_mul_of_nonneg_left xx.le (Int.natCast_nonneg h)]
      · apply Int.le_of_lt_add_one
        rw [Int.ediv_lt_iff_lt_mul nz]
        nlinarith [Int.natCast_nonneg (h*x.val)]
    · refine Fintype.mem_piFinset.mpr (fun i => ?_)
      refine mem_image.mpr ⟨(x.val : ZMod (p i)), mem_univ _, ?_⟩
      change _ = residue p (idx (proj Fin.val r h x)) i
      rw [coord]
      simp only [proj,Int.cast_sub,Int.cast_mul,Int.cast_natCast,r,inv_eq]
  apply (card_image_of_injective _ inj).symm.le.trans
  apply (card_le_card sub).trans
  unfold target
  rw [card_product,Fintype.card_piFinset, Int.card_Icc]
  apply Nat.mul_le_mul (by omega)
  exact prod_le_prod fun i _ => loc i

theorem total_cost (hi : Function.Injective p) (K : ℕ) (hsmall : ∀ i, K < p i) :
    cost Fin.val (fun x => (invertRows p hi x).val) K ≤
      K * ((K+1) * ∏ i, ((p i + 3)/2)) + 1 := by
  unfold cost
  apply Nat.add_le_add_right
  rw [show K * ((K+1) * ∏ i, ((p i + 3)/2)) = ∑ _j ∈ range K, ((K+1) * ∏ i, ((p i + 3)/2)) by simp]
  apply sum_le_sum
  intro j hj
  have hv := mem_range.mp hj
  exact (projection_bound p hi (j+1) (by omega) fun i => by have := hsmall i; omega).trans
    (Nat.mul_le_mul_right _ (by omega))
end
end Erdos69
end

/-! ## 7. First moment of the number of prime factors by counting divisors -/

section
open Finset
namespace Erdos69

theorem subsets_dvd (n : ℕ) (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [← Finset.card_powerset]
  have pf (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) :
      (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod fun _ h => (Nat.mem_primeFactors.mp (mem_powerset.mp hs h)).1
  apply card_le_card_of_injOn (fun s => ∏ p ∈ s, p)
  · intro s hs
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs)).trans
      (Nat.prod_primeFactors_dvd n), hn⟩
  · intro s hs t ht h
    exact (pf s hs).symm.trans ((congrArg Nat.primeFactors h).trans (pf t ht))

theorem harmonic (W L : ℕ) : ∑ i ∈ range (2^L), W/(i+1) ≤ W * (L+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ, mul_two, sum_range_add, mul_add W (L+1) 1, mul_one]
    apply Nat.add_le_add ih
    calc
      _ ≤ ∑ _i ∈ range (2^L), W/(2^L) := sum_le_sum fun i _ =>
        Nat.div_le_div_left (by omega) (by positivity)
      _ ≤ W := by simp [Nat.mul_div_le]

theorem divisor_average (W L : ℕ) (hw : W ≤ 2^L) :
    ∑ u ∈ range W, (u+1).divisors.card ≤ W*(L+1) := by
  have eq (u : ℕ) (hu : u ∈ range W) :
      (u+1).divisors.card = ∑ i ∈ range W, if i+1 ∣ u+1 then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    refine (card_bij (fun d _ => d-1) ?_ ?_ ?_)
    · intro d hd
      have hpos := Nat.pos_of_mem_divisors hd
      have hdiv := Nat.dvd_of_mem_divisors hd
      have := Nat.le_of_dvd (by omega : 0 < u+1) hdiv
      have := mem_range.mp hu
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hpos]⟩
    · intro a ha b hb hab
      have := Nat.pos_of_mem_divisors ha
      have := Nat.pos_of_mem_divisors hb
      omega
    · intro i hi
      exact ⟨i+1,Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2, by omega⟩,rfl⟩
  rw [sum_congr rfl eq, sum_comm]
  simp only [sum_boole,Nat.cast_id,Nat.card_multiples]
  exact (sum_le_sum_of_subset_of_nonneg (range_mono hw) (fun _ _ _ => Nat.zero_le _)).trans
    (harmonic W L)

theorem omega_average (W R : ℕ) (hw : W ≤ 2^(2^R)) :
    ∑ u ∈ range W, (u+1).primeFactors.card ≤ W*(R+2) := by
  have h (u : ℕ) : (u+1).primeFactors.card * 2^R ≤ R*2^R+(u+1).divisors.card := by
    let k := (u+1).primeFactors.card
    have h1 := Nat.mul_le_mul_right (2^R) (Nat.lt_two_pow_self (n:= k-R)).le
    by_cases hr : R ≤ k
    · rw [Nat.sub_mul,← pow_add,Nat.sub_add_cancel hr] at h1
      have h2 : 2^k ≤ (u+1).divisors.card := subsets_dvd _ (by omega)
      change k * 2^R ≤ _
      omega
    · exact (Nat.mul_le_mul_right _ (le_of_not_ge hr)).trans (Nat.le_add_right _ _)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^R)
  rw [sum_mul]
  apply (sum_le_sum fun u _ => h u).trans
  rw [sum_add_distrib, sum_const,card_range,smul_eq_mul]
  apply (Nat.add_le_add_left (divisor_average W _ hw) _).trans
  nlinarith [show W ≤ W*2^R from Nat.le_mul_of_pos_right _ (by positivity)]

theorem hit_count {W p : ℕ} (g : ℕ → ℕ) (_hp : 0 < p)
    (hinj : ∀ u < W, ∀ v < W, p ∣ g u → p ∣ g v → u ≡ v [MOD p]) :
    #( (range W).filter fun u => p ∣ g u) ≤ W/p + 1 := by
  rw [← card_range (W/p+1)]
  apply card_le_card_of_injOn (fun u => u/p)
  · intro u hu
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hu).1).le))
  · intro u hu v hv he
    obtain ⟨hu,h1⟩ := mem_filter.mp hu
    obtain ⟨hv,h2⟩ := mem_filter.mp hv
    have hm : u%p = v%p := hinj u (mem_range.mp hu) v (mem_range.mp hv) h1 h2
    have eq := Nat.div_add_mod u p
    change u/p = v/p at he
    rw [he,hm,Nat.div_add_mod] at eq
    exact eq.symm

theorem large_card (g W b : ℕ) (hw : 1 < W) (pos : 0 < g) (high : g ≤ W^b) :
    #(g.primeFactors.filter fun p => W < p) ≤ b := by
  let s := g.primeFactors.filter fun p => W < p
  have dv : (∏ p ∈ s, p) ∣ g := (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd g)
  have low : W^s.card ≤ ∏ p ∈ s, p := by
    rw [← prod_const]
    exact prod_le_prod fun p hp => (mem_filter.mp hp).2.le
  exact (pow_le_pow_iff_right₀ hw).mp (low.trans ((Nat.le_of_dvd pos dv).trans high))

theorem small_card (g : ℕ → ℕ) (W R : ℕ) (hw : W ≤ 2^(2^R))
    (hinj : ∀ p : ℕ, p.Prime → p ≤ W → ¬p ∣ W →
      ∀ u < W, ∀ v < W, p ∣ g u → p ∣ g v → u ≡ v [MOD p]) :
    ∑ u ∈ range W, #((g u).primeFactors.filter fun p => p ≤ W ∧ ¬p ∣ W) ≤ W*(R+3) := by
  let s := (Ioc 0 W).filter fun p => p.Prime ∧ ¬p ∣ W
  have hs : s.card ≤ W := by
    exact (card_filter_le _ _).trans (by simp)
  have h₁ (u : ℕ) : #((g u).primeFactors.filter fun p => p ≤ W ∧ ¬p ∣ W) ≤
      ∑ p ∈ s, if p ∣ g u then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    apply card_le_card
    intro p h
    obtain ⟨hm,hw,hn⟩ := mem_filter.mp h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hw⟩,hp,hn⟩,hd⟩
  refine (sum_le_sum (fun u _ => h₁ u)).trans ?_
  rw [sum_comm]
  simp only [sum_boole, Nat.cast_id]
  calc
    _ ≤ ∑ p ∈ s, (W/p+1) := by
      apply sum_le_sum
      intro p h
      obtain ⟨hi,hp,hn⟩ := mem_filter.mp h
      exact hit_count g hp.pos (hinj p hp (mem_Ioc.mp hi).2 hn)
    _ = (∑ u ∈ range W, #(s.filter fun p => p ∣ u+1)) + s.card := by
      rw [sum_add_distrib]
      have b (l : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] : #(l.filter P) = ∑ x ∈ l, if P x then 1 else 0 := by simp [sum_boole]
      simp only [← Nat.card_multiples,b]
      rw [sum_comm]; simp
    _ ≤ (∑ u ∈ range W, (u+1).primeFactors.card) + W := by
      apply Nat.add_le_add _ hs
      apply sum_le_sum
      intro u _
      apply card_le_card
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp h1).2.1,h2,by omega⟩
    _ ≤ _ := by nlinarith [omega_average W R hw]
end Erdos69
end

/-! ## 8. From depthwise estimates to the infinite binary tail -/

section
open Finset
namespace Erdos69
noncomputable section

theorem weight_sum (K B C : ℕ) :
    HasSum (fun j : ℕ => ((C:ℝ) + j + if K ≤ j then (B:ℝ) else 0) * (1/2:ℝ)^(j+1))
      ((C:ℝ) + 1 + B * (1/2:ℝ)^K) := by
  have geo : HasSum (fun j : ℕ => (1/2:ℝ)^(j+1)) 1 := by
    convert (hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).mul_right
      (1/2:ℝ) using 1
    · funext j; rw [pow_succ]
    · norm_num
  have shift : HasSum (fun j : ℕ => (if K ≤ j then (B:ℝ) else 0) * (1/2:ℝ)^(j+1))
      ((B:ℝ)*(1/2:ℝ)^K) := by
    apply (hasSum_nat_add_iff' K).mp
    rw [sum_eq_zero (fun j hj => by rw [if_neg (not_le.mpr (mem_range.mp hj)),zero_mul]),sub_zero]
    have zg := geo.mul_left ((B:ℝ)*(1/2:ℝ)^K)
    rw [mul_one] at zg
    refine zg.congr_fun ?_
    · intro j
      rw [if_pos (by omega : K ≤ j+K),show j+K+1=K+(j+1) by omega,pow_add _ K]; ring
  have lin : HasSum (fun j : ℕ => (j:ℝ)*(1/2:ℝ)^(j+1)) 1 := by
    convert (hasSum_coe_mul_geometric_of_norm_lt_one (r:=(1/2:ℝ))
      (by norm_num [Real.norm_eq_abs])).mul_right (1/2:ℝ) using 1
    · funext j; rw [pow_succ]; ring
    · norm_num
  simpa only [add_mul,mul_one] using ((geo.mul_left (C:ℝ)).add lin).add shift

theorem tail_average (e : ℕ → ℤ) (he : ∀ p, p.Prime → |e p| = 1)
    (W K C B : ℕ) (m : ℕ → ℕ) (a : ℤ)
    (ha : ∀ j : ℕ, ∑ u ∈ range W, |F e (m u+j) - (if j = 0 then 2*a else 0)| ≤
      (W:ℤ) * ((C:ℤ) + j + if K ≤ j then (B:ℤ) else 0)) :
    ∑ u ∈ range W, |tail e (m u) - a| ≤
      (W:ℝ) * ((C:ℝ) + 1 + B * (1/2:ℝ)^K) := by
  let f := fun u j : ℕ =>
    (F e (m u+j) : ℝ) * (1/2:ℝ)^(j+1) - if j = 0 then (a:ℝ) else 0
  have hs (u : ℕ) : HasSum (f u) (tail e (m u) - a) :=
    (tail_summable e he (m u)).hasSum.sub (hasSum_ite_eq (0:ℕ) (a:ℝ))
  have hn (u : ℕ) : HasSum (fun j => |f u j|) (∑' j, |f u j|) := (hs u).summable.abs.hasSum
  have hb (u : ℕ) : |tail e (m u) - a| ≤ ∑' j, |f u j| := by
    simpa only [Real.norm_eq_abs] using (hs u).norm_le_of_bounded (hn u)
      (fun j => by rw [Real.norm_eq_abs])
  refine (sum_le_sum fun u _ => hb u).trans ?_
  refine hasSum_le ?_ (hasSum_sum (s:=range W) (fun u _ => hn u)) ((weight_sum K B C).mul_left (W:ℝ))
  intro j
  have hx (u : ℕ) : |f u j| =
      |(F e (m u+j):ℝ) - (if j = 0 then 2*(a:ℝ) else 0)| * (1/2:ℝ)^(j+1) := by
    unfold f
    by_cases hj : j = 0
    · subst j; norm_num; rw [show (F e (m u):ℝ) * (1/2) - a =
          ((F e (m u):ℝ)-2*a) * (1/2) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<(1/2))]
    · simp [hj,abs_mul]
  simp_rw [hx]
  rw [← sum_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast ha j

theorem small_error {e : ℕ → ℤ} (he : ∀ p, p.Prime → |e p| = 1)
    (g : ℕ) (s : Finset ℕ) :
    |∑ p ∈ g.primeFactors \ s, e p| ≤ ((g.primeFactors \ s).card : ℤ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_of_eq
  rw [sum_congr rfl (g:=fun _ => (1:ℤ)) (fun p hp =>
    he p (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1)]
  simp
end
end Erdos69
end

/-! ## 9. The depthwise error from the different classes of primes -/

section
open Finset
namespace Erdos69

theorem body_estimate {e : ℕ → ℤ} (he : ∀ p, p.Prime → |e p| = 1)
    (W R K j : ℕ) (g : ℕ → ℕ) (S : Finset ℕ) (a : ℤ)
    (hw : 1 < W) (cap : W ≤ 2^(2^R))
    (hs : W.primeFactors.card ≤ R + S.card) (sub : S ⊆ W.primeFactors)
    (gpos : ∀ u < W, 0 < g u) (gmax : ∀ u < W, g u ≤ W^(4+j))
    (pl : ∀ u < W, j ≤ K → (∑ p ∈ (g u).primeFactors ∩ S, e p) =
      if j = 0 then 2*a else 0)
    (hinj : ∀ p : ℕ, p.Prime → p ≤ W → ¬p ∣ W →
      ∀ u < W, ∀ v < W, p ∣ g u → p ∣ g v → u ≡ v [MOD p]) :
    ∑ u ∈ range W, |F e (g u) - (if j = 0 then 2*a else 0)| ≤
      (W:ℤ) * ((↑(2*R+7:ℕ):ℤ) + j + if K ≤ j then (S.card:ℤ) else 0) := by
  let sm := fun u => (g u).primeFactors.filter fun p => p ≤ W ∧ ¬p ∣ W
  let big := fun u => (g u).primeFactors.filter fun p => W < p
  let L := W.primeFactors \ S
  have hl : L.card ≤ R := by
    unfold L
    rw [card_sdiff_of_subset sub]
    omega
  let extra := if K ≤ j then S.card else 0
  have bound (u : ℕ) (hu : u ∈ range W) :
      |F e (g u) - (if j = 0 then 2*a else 0)| ≤
       (↑((sm u).card + (R + (4+j) + extra)) : ℤ) := by
    let s := (g u).primeFactors
    have uu := mem_range.mp hu
    have hbig : (big u).card ≤ 4+j := large_card _ _ _ hw (gpos u uu) (gmax u uu)
    have hh : s \ S ⊆ sm u ∪ L ∪ big u := by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
      rcases le_or_gt p W with h3|h3
      · apply mem_union_left
        by_cases hd : p ∣ W
        · exact mem_union_right _ (mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
            ⟨(Nat.mem_primeFactors.mp h1).1,hd,by omega⟩,h2⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨h1,h3,hd⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h1,h3⟩)
    have hc : (s \ S).card ≤ (sm u).card + R + (4+j) := by
      exact (card_le_card hh).trans ((card_union_le _ _).trans
        (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hl _)) hbig))
    by_cases hj : j ≤ K
    · rw [← pl u uu hj]
      have hi : s \ (s ∩ S) = s \ S := by ext; simp
      have eq := sum_sdiff (f:=e) (inter_subset_left (s₁:=s) (s₂:=S))
      rw [hi] at eq
      change |(∑ p ∈ s, e p) - ∑ p ∈ s ∩ S, e p| ≤ _
      rw [← eq,add_sub_cancel_right]
      refine (small_error he (g u) S).trans ?_
      exact_mod_cast (show (s \ S).card ≤ (sm u).card + (R+(4+j)+extra) by omega)
    · rw [if_neg (by omega : j ≠ 0),sub_zero]
      have hss : s ⊆ (s \ S) ∪ S := by intro p hp; simp; tauto
      have hx : s.card ≤ (sm u).card + (R+(4+j)+extra) := by
        have h' := (card_le_card hss).trans (card_union_le _ _)
        unfold extra; rw [if_pos (by omega : K ≤ j)]; omega
      have hx' := small_error he (g u) ∅
      simp only [sdiff_empty] at hx'
      exact hx'.trans (by exact_mod_cast hx)
  refine (sum_le_sum bound).trans ?_
  have sn : ∑ u ∈ range W, (sm u).card ≤ W*(R+3) := small_card g W R cap hinj
  have total : ∑ u ∈ range W, ((sm u).card + (R + (4+j) + extra)) ≤
      W*(2*R+7+j+extra) := by
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
    nlinarith
  unfold extra at total
  exact_mod_cast total

end Erdos69
end

/-! ## 10. An entire arithmetic progression of candidate columns -/

section
open Finset
namespace Erdos69
noncomputable section

variable {N : ℕ}

theorem position_max {W A n : ℕ} (h : 1 < W) (hn : n ≤ W*W+W)
    (r : Fin N → ℕ) (i : Fin N) (hr : A*r i ≤ W) (j : ℕ) :
    positions A r n i + j ≤ W^(4+j) := by
  have hh := Nat.div_le_self (n+A*r i) (label A i.val)
  unfold positions
  induction j with
  | zero =>
    have h1 : W*W+W+W ≤ W^3 := by nlinarith [Nat.mul_le_mul_left (W*W) h]
    exact (by omega : _ ≤ W^3).trans (Nat.pow_le_pow_right (by omega) (by decide))
  | succ j ih =>
    rw [← Nat.add_assoc 4 j 1,pow_succ]
    have h2 : 0 < W^(4+j) := by positivity
    nlinarith

theorem step_injective {K W A n₀ p : ℕ} {r : Fin N → ℕ}
    (m : ℕ → Fin N → ℕ) (al : ∀ u, Aligned K A Fin.val r (W*(u+1)+n₀) (m u))
    (hp : p.Prime) (hn : ¬ p ∣ W) (i : Fin N) (j u v : ℕ)
    (hu : p ∣ m u i+j) (hv : p ∣ m v i+j) : u ≡ v [MOD p] := by
  let c := W+n₀+A*r i+label A i.val*j
  have h (t : ℕ) (ht : p ∣ m t i+j) : c+W*t ≡ 0 [MOD p] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    have d := dvd_mul_of_dvd_right ht (label A i.val)
    rw [mul_add,(al t).align] at d
    rw [show c+W*t = W*(t+1)+n₀+A*r i+label A i.val*j by unfold c; ring]
    exact d
  exact Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hn).gcd_eq_one
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) ((h u hu).trans (h v hv).symm))

theorem sample_column {e : ℕ → ℤ} (he : ∀ p, p.Prime → |e p| = 1)
    (A K R : ℕ) (r : Fin N → ℕ) (hr : Function.Injective r)
    (ha : N.factorial ∣ A) (hk : K < A)
    (S : Finset ℕ) (a : ℤ)
    (hs : ∀ p ∈ S, Nat.Prime p) (sumS : ∑ p ∈ S, e p = 2*a)
    (big : ∀ p ∈ S, ∀ i : Fin N, A*r i + K*label A i.val < p)
    (avoid : ∀ p ∈ S, ∀ i : Fin N, label A i.val < p)
    (small : S.card ≤ 2^K) (base : (∏ i : Fin N, moduli A i) ≤ 2^R)
    (margin : 2*N*(2*R+9) < |a|)
    (y : Fin N) :
    let W := (∏ i : Fin N, moduli A i) * ∏ p ∈ S, p
    1 < W → W ≤ 2^(2^R) → (∀ i, (K+1)*label A (i:Fin N).val ≤ W) →
    (∀ i, A*r i ≤ W) →
    ∃ (n : Fin W → ℕ) (m : Fin W → Fin N → ℕ),
      (∀ u, Aligned K A Fin.val r (n u) (m u)) ∧
      ∑ u, 2 * err e a y (m u) < ∑ _u : Fin W, |(a:ℝ)| := by
  let D := ∏ i : Fin N, moduli A i
  let P := ∏ p ∈ S, p
  let W := D*P
  dsimp only; intro hw cap high ar
  have dp : 0 < D := prod_pos fun i _ => by unfold moduli label; positivity
  have pp : 0 < P := prod_pos fun p h => (hs p h).pos
  have eq : W.primeFactors = D.primeFactors ∪ S := by
    unfold W P; rw [Nat.primeFactors_mul dp.ne' pp.ne',Nat.primeFactors_prod hs]
  have hdc : D.primeFactors.card ≤ R := by
    by_contra! hh
    exact (Nat.not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) hh))
      ((subsets_dvd D dp.ne').trans ((Nat.card_divisors_le_self _).trans base))
  have hc : W.primeFactors.card ≤ R + S.card := by
    rw [eq]; exact (card_union_le _ _).trans (Nat.add_le_add_right hdc _)
  have sub : S ⊆ W.primeFactors := by rw [eq]; exact subset_union_right
  have cp (i : Fin N) : (label A i.val).Coprime P := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    exact ((hs p h).coprime_iff_not_dvd.mpr fun d =>
      (Nat.not_le.mpr (avoid p h i)) (Nat.le_of_dvd (by unfold label; omega) d)).symm
  obtain ⟨n₀,hn,con⟩ := alignment_crt A P r y ha pp cp
  let n := fun u : ℕ => W*(u+1)+n₀
  let m := fun u => positions A r (n u)
  have al (u : ℕ) : Aligned K A Fin.val r (n u) (m u) := by
    apply aligned_of_residues r (con (u+1)).1
    intro i
    exact (high i).trans (by change W ≤ W*(u+1)+n₀; nlinarith)
  refine ⟨fun u => n u.val, fun u => m u.val, fun u => al _, ?_⟩
  have row (i : Fin N) :
      ∑ u ∈ range W, |tail e (m u i) - (if i = y then (a:ℝ) else 0)| ≤
        (W:ℝ) * ((2:ℝ)*R+9) := by
    let b : ℤ := if i = y then a else 0
    have eb : (if i = y then (a:ℝ) else 0) = (b:ℝ) := by simp [b]
    simp_rw [eb]
    refine (tail_average e he W K (2*R+7) S.card (fun u => m u i) b ?_).trans ?_
    · intro j
      refine body_estimate he W R K j (fun u => m u i+j) S b hw cap hc sub ?_ ?_ ?_ ?_
      · intro u _; change 0 < m u i + j; have := (al u).high i; omega
      · intro u hu
        apply position_max hw _ r i (ar i)
        change n u ≤ W*W+W
        unfold n
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hu) hn.le
      · intro u _ hj
        have pos : 0 < m u i+j := by have := (al u).high i; omega
        have eqs : (m u i+j).primeFactors ∩ S = if i = y ∧ j = 0 then S else ∅ := by
          ext p
          by_cases hp : p ∈ S
          · have hit := planted_hits hk hr (al u) y (hs p hp)
              ((dvd_prod_of_mem (fun p => p) hp).trans (con (u+1)).2)
              (big p hp) (avoid p hp) i j hj
            rw [mem_inter,Nat.mem_primeFactors,hit]
            split
            · rename_i hcond; exact iff_of_true ⟨⟨hs p hp,hcond,pos.ne'⟩,hp⟩ hp
            · rename_i hcond; exact iff_of_false (fun h => hcond h.1.2.1) (notMem_empty _)
          · simp [hp,apply_ite (fun s : Finset ℕ => p ∈ s)]
        rw [eqs]
        by_cases hy : i = y <;> by_cases hz : j = 0 <;> simp [hy,hz,b,sumS]
      · intro p hp _ hn' u _ v _ hu hv
        exact step_injective m al hp hn' i j u v hu hv
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have sm : (S.card:ℝ)*(1/2:ℝ)^K ≤ 1 := by
        rw [div_pow,one_pow,mul_one_div,div_le_one (by positivity)]
        exact_mod_cast small
      push_cast; linarith
  change ∑ u : Fin W, 2 * err e a y (m u.val) < _
  rw [Fin.sum_univ_eq_sum_range (fun u => 2 * err e a y (m u)) W,
    ← Finset.mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold err
  rw [sum_comm]
  have res := sum_le_sum (s:=univ) (fun i _ => row i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at res
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left res (by norm_num : (0:ℝ) ≤ 2)) ?_
  have mr : (2:ℝ)*N*(2*R+9) < |(a:ℝ)| := by exact_mod_cast margin
  rw [show (2:ℝ)*(N*(W*(2*R+9:ℝ))) = W*(2*N*(2*R+9:ℝ)) by ring]
  exact mul_lt_mul_of_pos_left mr (by positivity)
end
end Erdos69
end

/-! ## 11. Bertrand's theorem and selection of primes with a common sign -/

section
open Finset
namespace Erdos69

theorem primes_supply (Y : ℕ) (hy : 0 < Y) (t : ℕ) :
    ∃ S : Finset ℕ, S.card = t ∧ ∀ p ∈ S, Nat.Prime p ∧ Y < p ∧ p ≤ Y*2^t := by
  induction t with
  | zero => exact ⟨∅,by simp⟩
  | succ t ih =>
    obtain ⟨T,hc,hT⟩ := ih
    obtain ⟨p,hp,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (Y*2^t) (by positivity)
    have hm : p ∉ T := fun h => (Nat.not_le.mpr h1) (hT p h).2.2
    refine ⟨insert p T, by rw [card_insert_of_notMem hm,hc], ?_⟩
    intro q h
    rw [pow_succ]
    rcases mem_insert.mp h with rfl|h
    · have hle : Y ≤ Y*2^t := Nat.le_mul_of_pos_right Y (by positivity)
      exact ⟨hp,by omega,by nlinarith⟩
    · obtain ⟨hp',hq,hq'⟩ := hT q h
      exact ⟨hp',hq, by nlinarith⟩

theorem same_sign {e : ℕ → ℤ} (he : ∀ p, p.Prime → |e p| = 1)
    (Y : ℕ) (hy : 0 < Y) (M : ℕ) :
    ∃ (S : Finset ℕ) (a : ℤ), S.card = 2*M ∧ |a| = (M:ℤ) ∧
      (∑ p ∈ S, e p) = 2*a ∧ ∀ p ∈ S, Nat.Prime p ∧ Y < p ∧ p ≤ Y*2^(4*M) := by
  obtain ⟨T,hc,hT⟩ := primes_supply Y hy (4*M)
  have hh : ∃ s : ℤ, |s| = 1 ∧ 2*M ≤ #(T.filter (fun p => e p = s)) := by
    by_cases h : 2*M ≤ #(T.filter (fun p => e p = 1))
    · exact ⟨1,abs_one,h⟩
    have hn := card_filter_add_card_filter_not (s:=T) (fun p => e p = 1)
    refine ⟨-1,by norm_num,le_trans (by omega : 2*M ≤ #(T.filter (fun p => ¬ e p = 1))) ?_⟩
    apply card_le_card
    intro p hp
    obtain ⟨ht,hne⟩ := mem_filter.mp hp
    have := he p (hT p ht).1
    exact mem_filter.mpr ⟨ht,((abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp this).resolve_left hne⟩
  obtain ⟨s,hsg,hs⟩ := hh
  obtain ⟨S,sub,card⟩ := le_card_iff_exists_subset_card.mp hs
  refine ⟨S,M*s,card,by simp [abs_mul,hsg],?_,fun p hp => hT p (mem_filter.mp (sub hp)).1⟩
  rw [sum_congr rfl (fun p hp => (mem_filter.mp (sub hp)).2),sum_const,card,nsmul_eq_mul]
  push_cast; ring

theorem indexed_primes (Y : ℕ) (hy : 0 < Y) (t : ℕ) :
    ∃ p : Fin t → ℕ, Function.Injective p ∧ ∀ i, (p i).Prime ∧ Y < p i ∧ p i ≤ Y*2^t := by
  obtain ⟨T,hc,hT⟩ := primes_supply Y hy t
  let f := (Fintype.equivFinOfCardEq (show Fintype.card T = t by simpa using hc)).symm
  exact ⟨fun i => (f i).val, Subtype.val_injective.comp f.injective, fun i => hT _ (f i).property⟩

end Erdos69
end

/-! ## 12. Explicit bounds for labels and the progression modulus -/

section
open Finset
namespace Erdos69
variable {N K : ℕ}

theorem labels_size (hn : 100 ≤ N) (hk : K ≤ N) (r : Fin N → ℕ)
    (hr : ∀ i, r i < N) (i : Fin N) :
    let A := N.factorial
    let Y := 2^(4*N^2)
    A*r i + K*label A i.val ≤ Y ∧ (K+1)*label A i.val ≤ Y := by
  let H : ℕ := 2^(N^2)
  have hh : N < H := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by nlinarith : N ≤ N^2))
  have ha : N.factorial ≤ H := by
    refine (Nat.factorial_le_pow N).trans ?_
    unfold H
    rw [pow_two N,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have bound : H^2 + H*(1+H^2) ≤ H^4 := by
    nlinarith only [Nat.mul_le_mul_right (H^3) (show 3 ≤ H by omega),
      Nat.pow_le_pow_right (by omega : 0 < H) (by decide : 2 ≤ 3),
      Nat.pow_le_pow_right (by omega : 0 < H) (by decide : 1 ≤ 3)]
  have hL : label N.factorial i.val ≤ 1+H^2 :=
    Nat.add_le_add_left (by rw [sq]; exact Nat.mul_le_mul ha (i.isLt.le.trans hh.le)) _
  dsimp only
  rw [mul_comm 4,pow_mul]
  constructor
  · refine le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (by omega : K ≤ H) hL)) bound
    rw [sq]; exact Nat.mul_le_mul ha ((hr i).le.trans hh.le)
  · exact (Nat.mul_le_mul (by omega : K+1 ≤ H) hL).trans
      ((Nat.le_add_left _ _).trans bound)

theorem count_margin (hn : 100 ≤ N) : 2*N*(2*(8*N^3)+9) < N^5 := by
  nlinarith only [Nat.mul_le_mul_right (N^4) hn,show 0 < N by omega,
    Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 1 ≤ 4)]

theorem exponent_cap (hn : 100 ≤ N) :
    8*N^3+(4*N^2+4*N^5)*(2*N^5) ≤ 2^(8*N^3) := by
  have npos : 0 < N := by omega
  calc
    _ ≤ 24*N^10 := by
      nlinarith only [Nat.pow_le_pow_right npos (by decide : 3 ≤ 10),
        Nat.pow_le_pow_right npos (by decide : 7 ≤ 10)]
    _ ≤ N^11 := by rw [show 11=10+1 by rfl,pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ (2^N)^11 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by
        nlinarith [Nat.pow_le_pow_right npos (by decide : 2 ≤ 3)])

theorem products_bound (hn : 100 ≤ N) (hk : K ≤ N) (r : Fin N → ℕ)
    (hr : ∀ i, r i < N) (S : Finset ℕ) (sc : S.card = 2*N^5)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 2^(4*N^2) < p ∧ p ≤ 2^(4*N^2)*2^(4*N^5)) :
    let D := ∏ i : Fin N, moduli N.factorial i
    let W := D * ∏ p ∈ S, p
    D ≤ 2^(8*N^3) ∧ 2^(4*N^2) < W ∧ W ≤ 2^(2^(8*N^3)) := by
  let A := N.factorial
  let D := ∏ i : Fin N, moduli A i
  let Y := 2^(4*N^2)
  have hl (i : Fin N) : label A i.val ≤ Y :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)).trans (labels_size hn hk r hr i).2
  have hd : D ≤ 2^(8*N^3) := by
    calc
      D ≤ ∏ _ : Fin N, Y^2 := prod_le_prod fun i _ => Nat.pow_le_pow_left (hl i) _
      _ = 2^(8*N^3) := by
        rw [prod_const,card_univ,Fintype.card_fin]
        unfold Y
        rw [← pow_mul,← pow_mul]; congr 1; ring
  have hp : (∏ p ∈ S, p) ≤ 2^((4*N^2+4*N^5)*(2*N^5)) := by
    calc
      _ ≤ ∏ _p ∈ S, 2^(4*N^2)*2^(4*N^5) := prod_le_prod fun p h => (hs p h).2.2
      _ = _ := by rw [prod_const, sc,← pow_add,← pow_mul]
  refine ⟨hd,?_,?_⟩
  · obtain ⟨p,h⟩ := card_pos.mp (show 0 < S.card by rw [sc]; positivity)
    have pp : 0 < ∏ p ∈ S, p := prod_pos fun p h => (hs p h).1.pos
    have dp : 0 < D := prod_pos fun i _ => by unfold moduli label; positivity
    exact (hs p h).2.1.trans_le ((Nat.le_of_dvd pp (dvd_prod_of_mem (fun x => x) h)).trans
      (Nat.le_mul_of_pos_left _ dp))
  · refine (Nat.mul_le_mul hd hp).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (exponent_cap hn)

end Erdos69
end

/-! ## 13. Construction of a certificate from a compressed permutation -/

section
open Finset
namespace Erdos69
noncomputable section

theorem make_certificate {e : ℕ → ℤ} (he : ∀ p, p.Prime → |e p| = 1)
    {q : ℤ} (hq : 0 < q) {N K : ℕ} (hn : 100 ≤ N) (hk : K ≤ N)
    (r : Fin N → ℕ) (hinj : Function.Injective r) (hr : ∀ i, r i < N)
    (hc : cost Fin.val r K ≤ N) (small : 2*N^5 ≤ 2^K)
    (size : (2*q*(N:ℤ)^5)^N < (2:ℤ)^(K*(N-cost Fin.val r K))) :
    Nonempty (Certificate e q (Fin N)) := by
  let Y := 2^(4*N^2)
  let A := N.factorial
  obtain ⟨S,a,sc,aa,sa,hs⟩ := same_sign he Y (by positivity) (N^5)
  let W := (∏ i : Fin N, moduli A i) * ∏ p ∈ S, p
  obtain ⟨hd,hy,cap⟩ := products_bound hn hk r hr S sc hs
  have hw : 1 < W := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hy
  have hka : K < A := hk.trans_lt (Nat.lt_factorial_self (by omega))
  have margin : (2:ℤ)*N*(2*(8*(N:ℤ)^3)+9) < |a| := by
    rw [aa]; exact_mod_cast count_margin hn
  have hL (i : Fin N) : label A i.val ≤ Y :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)).trans (labels_size hn hk r hr i).2
  have small' : S.card ≤ 2^K := by rw [sc]; exact small
  have samples (y : Fin N) := sample_column he A K (8*N^3) r hinj (dvd_refl A) hka
    S a (fun p hp => (hs p hp).1) sa
    (fun p hp i => (labels_size hn hk r hr i).1.trans_lt (hs p hp).2.1)
    (fun p hp i => (hL i).trans_lt (hs p hp).2.1)
    small' hd (by exact_mod_cast margin) y hw cap
    (fun i => (labels_size hn hk r hr i).2.trans hy.le)
    (fun i => (Nat.le_add_right _ _).trans ((labels_size hn hk r hr i).1.trans hy.le))
  choose n m h using samples
  refine ⟨⟨K,A,Fin.val,r,Nat.factorial_dvd_factorial hk,a,?_,?_,W,n,m,
    fun y => (h y).1,fun y => (h y).2⟩⟩
  · rw [Fintype.card_fin]; exact hc
  · rw [Fintype.card_fin,abs_mul,abs_of_pos hq,aa, Nat.cast_pow,← mul_assoc]
    exact size

end
end Erdos69
end

/-! ## 14. Existence of a sufficiently compressed permutation -/

section
open Finset
namespace Erdos69
noncomputable section

theorem exp_room (k : ℕ) (hk : 32 ≤ k) : 2000*k^2 < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ 2 n]; nlinarith

theorem product_saving {k : ℕ} (p : Fin (12*k) → ℕ) (hp : ∀ i, 9 ≤ p i) :
    (2^k)^4 * ∏ i, ((p i + 3)/2) ≤ modulus p := by
  let t := 12*k
  have hh : (2^k)^4 * (3:ℕ)^t ≤ 4^t := by
    unfold t
    rw [← pow_mul, mul_comm k 4, show 12*k=3*(4*k) by ring,
      pow_mul 3,pow_mul 4,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have h : 4^t * (∏ i, ((p i+3)/2)) ≤ 3^t * modulus p := by
    have h' : (∏ i, 4*((p i+3)/2)) ≤ ∏ i, 3*p i :=
      prod_le_prod fun i _ => by have := hp i; omega
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h'
    exact h'
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^t)
  rw [← mul_assoc,mul_comm (3^t)]
  exact (Nat.mul_le_mul_right _ hh).trans h

theorem rows_exist (k : ℕ) (hk : 32 ≤ k) :
    ∃ (N : ℕ) (r : Fin N → ℕ), 100 ≤ N ∧ 2^k ≤ N ∧ N ≤ 2^(156*k^2) ∧
      Function.Injective r ∧ (∀ i, r i < N) ∧ 2*cost Fin.val r (2^k) ≤ N := by
  let K := 2^k
  have hK : 100 ≤ K := by unfold K; have := exp_room k hk; nlinarith
  obtain ⟨p,hi,hp⟩ := indexed_primes K (by omega) (12*k)
  letI : ∀ i, Fact (p i).Prime := fun i => ⟨(hp i).1⟩
  let r := fun i => (invertRows p hi i).val
  let N := modulus p
  have hpos : 0 < N := prod_pos fun i _ => (hp i).1.pos
  let z : Fin (12*k) := ⟨0,by omega⟩
  have hn : K ≤ N := (hp z).2.1.le.trans (Nat.le_of_dvd hpos (dvd_prod_of_mem p (mem_univ z)))
  refine ⟨N,r,hK.trans hn,hn,?_,Fin.val_injective.comp (invertRows p hi).injective,
    fun i => (invertRows p hi i).isLt,?_⟩
  · calc
      N ≤ ∏ _i : Fin (12*k), K*2^(12*k) := prod_le_prod fun i _ => (hp i).2.2
      _ = _ := by
        unfold K
        rw [prod_const,card_univ,Fintype.card_fin,←pow_add,←pow_mul]
        congr 1; ring
  · have sav := product_saving p (fun i => by have := (hp i).2.1; omega)
    have hb : 4*K*(K+1) ≤ K^4 := by
      nlinarith only [Nat.mul_le_mul_right (K^2) (by nlinarith : 8 ≤ K^2),
        Nat.pow_le_pow_right (by omega : 0 < K) (by decide : 1 ≤ 2)]
    let L := ∏ i, ((p i+3)/2)
    have h1 : 4*(K*((K+1)*L)) ≤ N := by
      rw [show 4*(K*((K+1)*L)) = 4*K*(K+1)*L by ring]
      exact (Nat.mul_le_mul_right L hb).trans sav
    have h2 : cost Fin.val r K ≤ K*((K+1)*L)+1 :=
      total_cost p hi K (fun i => (hp i).2.1)
    change 2*cost Fin.val r K ≤ N
    omega
end
end Erdos69
end

/-! ## 15. Unconditional supply, the signed theorem and Erdős Problem 69 -/

section
open Finset
namespace Erdos69

theorem certificates (e : ℕ → ℤ) (he : ∀ p, p.Prime → |e p| = 1)
    (q : ℤ) (hq : 0 < q) : ∃ N : ℕ, Nonempty (Certificate e q (Fin N)) := by
  let k := q.toNat + 32
  have hk : 32 ≤ k := by unfold k; omega
  have hqk : q.toNat ≤ 2^k := le_trans (by unfold k; omega : q.toNat ≤ k) Nat.lt_two_pow_self.le
  obtain ⟨N,r,hn,hK,top,hi,hr,hc⟩ := rows_exist k hk
  let E := 1+k+780*k^2
  have room : 2*E < 2^k := by
    unfold E; nlinarith [exp_room k hk]
  have hn5 : N^5 ≤ 2^(780*k^2) := by
    refine (Nat.pow_le_pow_left top 5).trans ?_
    rw [← pow_mul,show 156*k^2*5 = 780*k^2 by ring]
  have sm : 2*N^5 ≤ 2^(2^k) := by
    refine (Nat.mul_le_mul_left 2 hn5).trans ?_
    rw [mul_comm,← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    unfold E at room; omega
  refine ⟨N,make_certificate he hq hn hK r hi hr (by omega) sm ?_⟩
  let s := cost Fin.val r (2^k)
  have heN : E*N < 2^k*(N-s) := by
    have hd : 2*s ≤ N := hc
    nlinarith only [Nat.mul_lt_mul_of_pos_right room (by omega : 0 < N),
      Nat.mul_le_mul_left (2^k) (by omega : N ≤ 2*(N-s))]
  have hb : 2*q.toNat*N^5 ≤ 2^E := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hqk) hn5).trans ?_
    unfold E
    rw [pow_add 2 (1+k),pow_add 2 1,pow_one]
  have res : (2*q.toNat*N^5)^N < 2^(2^k*(N-s)) := by
    refine lt_of_le_of_lt (Nat.pow_le_pow_left hb N) ?_
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) heN
  have cast : (q.toNat:ℤ) = q := Int.toNat_of_nonneg hq.le
  rw [← cast]
  exact_mod_cast res

/-- Irrationality for all signs, with no restriction on the values at nonprimes. -/
theorem signed_prime_lambert_irrational (e : ℕ → ℤ)
    (he : ∀ p, p.Prime → |e p| = 1) : Irrational (lambert e) :=
  irrational_of_certificates e he (certificates e he)

/-- Erdős Problem 69, with the sum over primes written using an indicator. -/
theorem erdos69 : Irrational (∑' p : ℕ, if p.Prime then (1:ℝ)/(2^p-1) else 0) := by
  simpa only [lambert,Int.cast_one] using
    signed_prime_lambert_irrational (fun _ => 1) (fun _ _ => abs_one)


/-- Both series converge to the same irrational real number. At n = 0
the empty factor set contributes zero, so the second sum starts effectively at 1. -/
theorem paper_theorem (e : ℕ → ℤ) (he : ∀ p, p.Prime → |e p| = 1) :
    ∃ S : ℝ, HasSum (fun p : ℕ => if p.Prime then (e p : ℝ) / (2^p - 1) else 0) S ∧
      HasSum (fun n : ℕ => ((∑ p ∈ n.primeFactors, e p : ℤ) : ℝ) / 2^n) S ∧
      Irrational S := by
  refine ⟨lambert e,prime_sum e he,?_,signed_prime_lambert_irrational e he⟩
  simpa only [F,div_pow,one_pow,mul_one_div] using lambert_series e he

/-- The signed result written directly as a sum indexed by the primes.
The sign function is defined only on primes. -/
theorem signed_on_primes (ε : Nat.Primes → ℤ) (hε : ∀ p, ε p = 1 ∨ ε p = -1) :
    Irrational (∑' p : Nat.Primes, (ε p : ℝ) / (2^p.val - 1)) := by
  let e : ℕ → ℤ := fun p => if h : p.Prime then ε ⟨p,h⟩ else 0
  have he (p : ℕ) (h : p.Prime) : |e p| = 1 := by
    unfold e
    rw [dif_pos h]
    rcases hε ⟨p,h⟩ with hh|hh <;> rw [hh] <;> norm_num
  let f := fun p : ℕ => (e p : ℝ) / (2^p - 1)
  have hs : (∑' p : Nat.Primes, (ε p : ℝ) / (2^p.val - 1)) = lambert e := by
    calc
      _ = ∑' p : {p : ℕ | p.Prime}, f p.val := by
        apply tsum_congr
        intro p
        simp only [f,e,dif_pos p.property]
        rfl
      _ = lambert e := by
        rw [tsum_subtype {p : ℕ | p.Prime} f]
        apply tsum_congr
        intro p
        rw [Set.indicator_apply]
        rfl
  rw [hs]
  exact signed_prime_lambert_irrational e he

/-- The prime-indexed formulation of the original problem. -/
theorem positive_on_primes : Irrational (∑' p : Nat.Primes, (1:ℝ) / (2^p.val - 1)) := by
  simpa only [Int.cast_one] using signed_on_primes (fun _ => 1) (fun _ => Or.inl rfl)

/-- Original formulation beginning at n = 2, counting each distinct prime once. -/
theorem distinct_prime_factors :
    Irrational (∑' n : ℕ, ((n+2).primeFactors.card : ℝ) / 2^(n+2)) := by
  obtain ⟨S,_,h,irr⟩ := paper_theorem (fun _ => 1) (fun _ _ => abs_one)
  have s := (hasSum_nat_add_iff' 2).mpr h
  simp [Finset.sum_range_succ] at s
  rw [s.tsum_eq]
  exact irr

end Erdos69

#print axioms Erdos69.distinct_prime_factors
#print axioms Erdos69.signed_on_primes
#print axioms Erdos69.positive_on_primes
#print axioms Erdos69.paper_theorem
#print axioms Erdos69.signed_prime_lambert_irrational
#print axioms Erdos69.erdos69
end
