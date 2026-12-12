-- trureturing-ref: 8e9aaf9c60afecff0af6c95a63afa99573210e8c
import Target
import D5.S3.Combinatorics.SpectralGraph.SpinalWeightedFiedlerRefutation
import D5.S3.Combinatorics.SpectralGraph.FiedlerResistanceConnectedSpectral

set_option autoImplicit false

open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.SpectralGraph
open FiedlerResistanceInvariantWeightsRefutation (lambda2 wLap)
open FiedlerResistanceK2mOptimizer (lap_mul lap_sum)
open FiedlerResistanceConnectedSpectral (lambda_spectral lap_psd positive_shift psd_rayleigh)

private theorem pinedaLapEqMulVec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) (u : Fin n → ℝ) (i : Fin n) :
    pinedaWeightedLaplacian G (fun v z => w s(v, z)) u i = (wLap G w *ᵥ u) i := by
  simp only [pinedaWeightedLaplacian, lap_mul, Finset.sum_filter] <;>
    exact Finset.sum_congr rfl (fun j _ => by
      by_cases hj : G.Adj i j <;> simp [hj])

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro target
  apply SpinalWeightedFiedlerRefutation.result
  intro n G adjDec w hn htree hw hspine u hu heigen x y hmax hmin
  have hpositive (i j : Fin n) (hij : G.Adj i j) : 0 < w s(i, j) :=
    hw _ (SimpleGraph.mem_edgeSet.mpr hij)
  have hsymm (i j : Fin n) (_ : G.Adj i j) : w s(i, j) = w s(j, i) :=
    congrArg w (Sym2.eq_swap (a := i) (b := j))
  obtain ⟨a, b, P, hP, _⟩ := hspine
  have hspineTarget : pinedaIsSpine G P := by
    simpa only [pinedaIsSpine, SpinalWeightedFiedlerRefutation.IsSpine,
      SimpleGraph.ncard_neighborSet] using hP
  -- The arbitrary positive weight assertion applies to the restricted inputs of claim.
  have hextrema := (target n hn G htree (fun i j => w s(i, j)) hsymm hpositive).1
    ⟨a, b, P, hspineTarget⟩
  have hnpos : 0 < n := by omega
  have hpsd := lap_psd G w (fun i j hij => (hpositive i j hij).le)
  have hshift := positive_shift hnpos G htree.connected w hpositive
  obtain ⟨hlambda, hlower, _⟩ := lambda_spectral hn G w hpsd hshift
  have hsum : ∑ i, u i = 0 := by
    have h := lap_sum G w u
    rw [heigen] at h
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left hlambda.ne'
  refine hextrema u (lambda2 G w) hu hlambda hsum ?_ ?_ x y hmax hmin
  · intro i
    simp only [pinedaLapEqMulVec, heigen, Pi.smul_apply, smul_eq_mul]
  · intro v hv
    simpa only [pinedaLapEqMulVec, dotProduct, pow_two] using
      psd_rayleigh G w (lambda2 G w) hlower v hv
