import New.Reduction.PrimeSums
import New.Reduction.Lattices.Colength
import TauCeti.RingTheory.Valuation.ColengthDvd
import Mathlib.NumberTheory.Padics.PadicIntegers
import Lean

/-!
Run from the Blueprint root with `./scripts/ro.sh lake env lean scripts/check_wave5_witnesses.lean`.
Wave 5 checks the signed windows of Chapter 10 and the row order of Chapter 13.
The final check rejects any axiom outside the standard three, including in the upstream results.
-/

namespace Wave5

section PrimeSums

open New Real Finset

/-- Only the two class windows share the constant c_q. The unrestricted window keeps c₁. -/
theorem main_column (A B L₁ Lx c₁ cq φ : ℝ) :
    A * (L₁ + c₁) + B * (Lx / φ + cq) - B * (L₁ / φ + cq) =
      A * (L₁ + c₁) + B * (Lx - L₁) / φ := by
  ring

/-- Subtract the entire main column and restore the common factor a. -/
theorem three_rows (a A B R₁ Rx Rx₁ L₁ Lx c₁ cq φ : ℝ) :
    a * (A * (R₁ + L₁ + c₁) + B * (Rx + Lx / φ + cq) - B * (Rx₁ + L₁ / φ + cq)) -
      a * (A * (L₁ + c₁) + B * (Lx - L₁) / φ) =
    a * (A * R₁ + B * (Rx - Rx₁)) := by
  rw [← main_column A B L₁ Lx c₁ cq φ]
  ring

variable {P : Parameters} (D : Data P)

/-- Expand the actual translated sums, keeping all three signed rows before cancellation. -/
theorem signed_windows :
    ∑ τ ∈ D.aPlaces, D.primeSum D.a τ =
      D.a * (#D.aPlaces * (primeRemainder P.d 1 D.x₁ + D.logX₁ + (logDerivMean P.d 1 1).re) +
        #D.bPlaces * (primeRemainder P.d P.q₀ D.x + D.logX / P.q₀.totient +
          (logDerivMean P.d P.q₀ 1).re) -
        #D.bPlaces * (primeRemainder P.d P.q₀ D.x₁ + D.logX₁ / P.q₀.totient +
          (logDerivMean P.d P.q₀ 1).re)) := by
  simp only [Data.primeSum]
  rw [sum_comm, sum_congr rfl fun n _ ↦ D.sum_aPlaces_lambdaKResidueClass_mul_posPart n]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_lambdaKResidueClass_mul_posPart (q := 1) D.a (exp_pos D.logX₁) D.le_of_hasLogBound,
    sum_lambdaKResidueClass_mul_posPart (q := P.q₀) D.a (exp_pos D.logX) D.le_of_hasLogBound,
    sum_lambdaKResidueClass_mul_posPart (q := P.q₀) D.a (exp_pos D.logX₁) D.le_of_hasLogBound,
    log_exp D.logX, log_exp D.logX₁, Nat.totient_one, Nat.cast_one, div_one]
  ring

/-- The displayed order puts the unrestricted contribution first. -/
theorem total_remainder :
    D.totalRemainder = D.a * (#D.aPlaces * primeRemainder P.d 1 D.x₁ +
      #D.bPlaces * (primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁)) := by
  rw [Data.totalRemainder, sum_sub_distrib, sum_const, nsmul_eq_mul, signed_windows,
    D.card_aPlaces_mul_mainPrimeSum, ← mul_div_assoc]
  exact three_rows _ _ _ _ _ _ _ _ _ _ _

end PrimeSums

noncomputable section Lattices

variable (O : Type*) [CommRing O]

def M : Submodule O (Fin 2 → O) := ⊤
def N := M O ⊓ Submodule.comap (LinearMap.proj (0 : Fin 2)) (Ideal.span {(2 : O)})
def P := N O ⊓ Submodule.comap (LinearMap.proj (1 : Fin 2)) (Ideal.span {(4 : O)})

theorem mem_N (v : Fin 2 → O) : v ∈ N O ↔ (2 : O) ∣ v 0 := by
  simp [N, M, Submodule.mem_comap, Ideal.mem_span_singleton]

theorem mem_P (v : Fin 2 → O) : v ∈ P O ↔ (2 : O) ∣ v 0 ∧ (4 : O) ∣ v 1 := by
  simp [P, mem_N, Submodule.mem_comap, Ideal.mem_span_singleton]

/-- Two coordinate tests for arbitrary families, in the Tau Ceti formulation. -/
theorem coordinate_bounds [PreValuationRing O] :
    Submodule.ColengthDvd (M O) (N O) 2 ∧ Submodule.ColengthDvd (N O) (P O) 4 ∧
    Submodule.ColengthDvd (M O) (P O) 8 := by
  have h₁ := Submodule.colengthDvd_inf_comap_span (M O) (LinearMap.proj 0) 2
  have h₂ := Submodule.colengthDvd_inf_comap_span (N O) (LinearMap.proj 1) 4
  refine ⟨h₁, h₂, ?_⟩
  rw [← show (2 : O) * 4 = 8 by norm_num]
  exact h₁.trans h₂

/-- Transfer the two steps and also check composition through the RH wrapper. -/
theorem universal_bounds [PreValuationRing O] :
    New.ColengthDvd (M O) (N O) 2 ∧ New.ColengthDvd (N O) (P O) 4 ∧
    New.ColengthDvd (M O) (P O) 8 := by
  obtain ⟨h₁, h₂, _⟩ := coordinate_bounds O
  have f : New.ColengthDvd (M O) (N O) 2 := Submodule.colengthDvd_iff.mp h₁
  have g : New.ColengthDvd (N O) (P O) 4 := Submodule.colengthDvd_iff.mp h₂
  exact ⟨f, g, by simpa only [show (2 : O) * 4 = 8 by norm_num] using f.trans g⟩

def U : Matrix (Fin 2) (Fin 2) O := !![2, 1; 0, 1]
def V : Matrix (Fin 2) (Fin 2) O := !![1, -1; 0, 4]

/-- Row combinations in the definition of colength act by left multiplication. -/
theorem row_action (T F : Matrix (Fin 2) (Fin 2) O) (i : Fin 2) :
    ∑ k, T i k • F k = (T * F) i := by
  ext j
  simp [Finset.sum_apply, Matrix.mul_apply]

theorem det_U : (U O).det = 2 := by norm_num [U, Matrix.det_fin_two]
theorem det_V : (V O).det = 4 := by norm_num [V, Matrix.det_fin_two]

theorem forward : V O * U O = !![2, 0; 0, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [U, V, Matrix.mul_apply, Fin.sum_univ_two]

theorem reverse : U O * V O = !![2, 2; 0, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [U, V, Matrix.mul_apply, Fin.sum_univ_two]

theorem both_dets : (V O * U O).det = 8 ∧ (U O * V O).det = 8 := by
  norm_num [Matrix.det_mul, det_U, det_V]

theorem rows_U (i : Fin 2) : U O i ∈ N O := by
  rw [mem_N]
  fin_cases i <;> simp [U]

theorem rows_VU (i : Fin 2) : (V O * U O) i ∈ P O := by
  rw [forward, mem_P]
  fin_cases i <;> simp

/-- Apply the two matrices to the single family of rows of the identity. -/
theorem worked_family (i : Fin 2) :
    (1 : Matrix (Fin 2) (Fin 2) O) i ∈ M O ∧
    (∑ k, U O i k • (1 : Matrix (Fin 2) (Fin 2) O) k) ∈ N O ∧
    (∑ j, V O i j • ∑ k, U O j k • (1 : Matrix (Fin 2) (Fin 2) O) k) ∈ P O := by
  simp only [row_action, Matrix.mul_one]
  exact ⟨Submodule.mem_top, rows_U O i, rows_VU O i⟩

theorem wrong_row (h42 : ¬ (4 : O) ∣ 2) : (U O * V O) 0 ∉ P O := by
  rw [reverse, mem_P]
  exact fun h ↦ h42 h.2

theorem four_not_dvd_two : ¬ (4 : ℤ_[2]) ∣ 2 := by
  have hp : Prime (2 : ℤ_[2]) := by simpa using (PadicInt.prime_p (p := 2))
  rintro ⟨x, hx⟩
  apply hp.not_isUnit
  apply isUnit_of_dvd_one
  refine ⟨x, mul_left_cancel₀ hp.ne_zero ?_⟩
  rw [mul_one, ← mul_assoc, show (2 : ℤ_[2]) * 2 = 4 by norm_num]
  exact hx

theorem padic_example :
    New.ColengthDvd (M ℤ_[2]) (P ℤ_[2]) 8 ∧ (U ℤ_[2] * V ℤ_[2]) 0 ∉ P ℤ_[2] :=
  ⟨(universal_bounds ℤ_[2]).2.2, wrong_row ℤ_[2] four_not_dvd_two⟩

end Lattices

open Lean Elab Command

-- Resolve each named upstream declaration and audit the transitive axiom footprint.
run_cmd do
  let upstream := #[
    ``New.Data.primeSum, ``New.lambdaKResidueClass_eq_ite, ``New.Data.card_filter_mem_bPlaces,
    ``New.Data.sum_aPlaces_lambdaKResidueClass_mul_posPart, ``New.sum_lambdaKResidueClass_mul_posPart,
    ``New.Data.sum_aPlaces_primeSum, ``New.Data.f_eq_card_aPlaces_mul, ``New.Data.sum_log_weight,
    ``New.Data.card_aPlaces_mul_mainPrimeSum, ``New.Data.totalRemainder_eq,
    ``New.ColengthDvd, ``New.ColengthDvd.trans, ``Submodule.ColengthDvd,
    ``Submodule.ColengthDvd.trans, ``Submodule.colengthDvd_inf_comap_span]
  let witnesses := #[
    ``main_column, ``three_rows, ``signed_windows, ``total_remainder, ``mem_N, ``mem_P,
    ``coordinate_bounds, ``universal_bounds, ``row_action, ``det_U, ``det_V, ``forward,
    ``reverse, ``both_dets, ``rows_U, ``rows_VU, ``worked_family, ``wrong_row,
    ``four_not_dvd_two, ``padic_example]
  let mut seen := #[]
  for decl in upstream ++ witnesses do
    for ax in ← collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
      unless seen.contains ax do seen := seen.push ax
  logInfo m!"Wave 5 verified {upstream.size} upstream declarations and {witnesses.size} witnesses. Axioms {seen}."

end Wave5
