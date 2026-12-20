module
public import PhysicalGibbsCompressionEffects
public import PlatypusFrenkelDPI

@[expose] public section
namespace HeterogeneousPlatypus
open PlatypusSpectralEffects PlatypusFrenkelEntropy
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem relativeEntropy_measureSite [Nonempty ι]
    (W : Matrix ι ι ℂ) (hW : W.PosSemidef)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) :
    entropyDifference (measureSite (pureLift W)) (measureSite M)
      (measureSite_posSemidef _ (pureLift_posSemidef W hW)).isHermitian
      (measureSite_posDef M hM).isHermitian ≤
    entropyDifference (pureLift W) M (pureLift_posSemidef W hW).isHermitian hM.isHermitian := by
  refine PlatypusFrenkelDPI.relativeEntropy_postprocess
    (pureLift_posSemidef W hW) hM.posSemidef
    (measureSite_posSemidef _ (pureLift_posSemidef W hW)) (measureSite_posDef M hM).posSemidef
    (fun i hi => ?_) (fun i hi => ?_) (congrArg Complex.re (measureSite_trace _)) ?_
  · exact ((hM.eigenvalues_pos i).ne' hi).elim
  · exact (((measureSite_posDef M hM).eigenvalues_pos i).ne' hi).elim
  · intro P hP
    exact ⟨liftEffect P, lift_general_effect P hP, measurement_pairing _ _, measurement_pairing _ _⟩

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.relativeEntropy_measureSite
