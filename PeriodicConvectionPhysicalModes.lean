import PeriodicPacketFrame

open scoped ComplexConjugate

namespace NavierStokes

/-- The finite character sum with physical velocity coefficients. -/
noncomputable def periodicComplexVelocityModeSum (S : Finset WaveVector)
    (a : WaveVector → ComplexVelocity) (x : PacketTorus) (i : Fin 3) : ℂ :=
  ∑ q ∈ S, a q i * UnitAddTorus.mFourier q x

/-- The receiver factor after transferring the spatial derivative to the
    output coefficient in the signed convolution. -/
noncomputable def periodicComplexReceiverDerivativeModeSum (S : Finset WaveVector)
    (v : WaveVector → ComplexVelocity) (x : PacketTorus) (j i : Fin 3) : ℂ :=
  ∑ q ∈ S, (frequencyUnit * (q j : ℂ) * conj (v q i)) * UnitAddTorus.mFourier (-q) x

end NavierStokes
