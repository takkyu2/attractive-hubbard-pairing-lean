module

public import Pairing.ModelCheck
public import Pairing.TorqueResult

/-! # Doped attractive Hubbard model in two and three dimensions -/

public section
namespace AH

theorem fermions : CAR := canonical
theorem peierls_response : TwistLaw := physical
theorem paired_phases : LowTemperature := Ordered.low_temperature

end AH
