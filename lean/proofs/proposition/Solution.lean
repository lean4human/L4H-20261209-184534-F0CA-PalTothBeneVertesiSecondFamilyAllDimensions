-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Entanglement.BoundEntanglement.SecondFamilyAllDimensions

open D5.S3.Quantum.Entanglement.BoundEntanglement
open D5.S3.Quantum.Entanglement.AbsolutePPT

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, SecondFamilyAllDimensions.claim,
    PalTothSecondFamily.IsSecondFamilyData, SecondFamilyAllDimensions.IsSecondFamilyData,
    PalTothSecondFamily.multiplicity, SecondFamilyAllDimensions.multiplicity,
    PalTothSecondFamily.tVec, SecondFamilyAllDimensions.tVec,
    PalTothSecondFamily.partialTranspose, Bipartite.partialTranspose]
    using SecondFamilyAllDimensions.result
