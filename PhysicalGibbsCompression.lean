module
public import PhysicalGibbsCompressionDPI
public import PhysicalGibbsCompressionDiagonal
public import PhysicalGibbsCompressionLift

@[expose] public section
namespace HeterogeneousPlatypus
open PlatypusSpectralEffects PlatypusFrenkelEntropy
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open PlatypusMatrixLogWeights PlatypusTraceExpVariational PlatypusBlockEntropy
open PlatypusGibbsDensity PlatypusSpectralComposition PlatypusPauliBlocks

theorem gibbs_compressed_trace_le_born [Nonempty ι]
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) :
    (matExp (compressedLog_hermitian M hM)).trace.re ≤ (opTrace (siteBlock M false)).re := by
  let hH := compressedLog_hermitian M hM
  let W := gibbs hH
  have hW : W.PosSemidef := (gibbs_pd hH).posSemidef
  have hWt : W.trace = 1 := gibbs_trace hH
  have hd := relativeEntropy_measureSite W hW M hM
  rw [relativeEntropy_measureSite_exact W hW hWt M hM, pureLift_entropyDifference W hW M hM] at hd
  have hg := gibbs_attain hH
  change (W * compressedLog M hM).trace.re + matEntropy hW.isHermitian = _ at hg
  change -Real.log (opTrace (siteBlock M false)).re ≤
    -(matEntropy hW.isHermitian + (W * compressedLog M hM).trace.re) at hd
  have hc : 0 < (opTrace (siteBlock M false)).re :=
    (Complex.pos_iff.mp ((measureSite_posDef M hM).diag_pos (i := false))).1
  by_contra! hh
  have ht := Real.log_lt_log hc hh
  linarith

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.gibbs_compressed_trace_le_born
