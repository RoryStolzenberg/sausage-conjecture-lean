import SausageLean.AllD.FWCertSound
import FWCert.D42
import FWCert.D43
import FWCert.D44
import FWCert.D45
import FWCert.D46
import FWCert.D47
import FWCert.D48
import FWCert.D49
import FWCert.D50
import FWCert.D51
import FWCert.D52
import FWCert.D53
import FWCert.D54
import FWCert.D55
import FWCert.D56
import FWCert.D57
import FWCert.D58
import FWCert.D59
import FWCert.D60
import FWCert.D61
import FWCert.D62
import FWCert.D63
import FWCert.D64
import FWCert.D65
import FWCert.D66
import FWCert.D67
import FWCert.D68
import FWCert.D69
import FWCert.D70
import FWCert.D71
import FWCert.D72
import FWCert.D73
import FWCert.D74
import FWCert.D75
import FWCert.D76
import FWCert.D77
import FWCert.D78
import FWCert.D79
import FWCert.D80
import FWCert.D81
import FWCert.D82
import FWCert.D83
import FWCert.D84
import FWCert.D85
import FWCert.D86
import FWCert.D87
import FWCert.D88
import FWCert.D89
import FWCert.D90
import FWCert.D91
import FWCert.D92
import FWCert.D93
import FWCert.D94
import FWCert.D95
import FWCert.D96
import FWCert.D97
import FWCert.D98
import FWCert.D99

/-!
# `lem:fw-cert`: `B(d, k) ≥ 1.1421 T_d` for `d ∈ [42, 99]` and `k ∈ [3, d]`

`lem:fw-cert` (Supplement, item S.4), by one kernel-checked piece table per `d`: the table of `d`
proves `fw_cert_D<d>` through `FwcG.fw_cert_of_check` (`AllD/FWCertSound.lean`), and the theorem
below dispatches on `d`. The tables are generated (`FWCert.D<d>`); each is checked by
`decide +kernel` block by block, and its `k` gate once per `k`.
-/

namespace Sausage.AllD

/-- **`lem:fw-cert`** (Supplement, item S.4): "For every integer `d ∈ [42, 99]` and every integer
`k ∈ [3, d]`, `B(d, k) ≥ 1.1421 T_d`". Binder-identical to `fw_cert` in `AllD/Statements.lean`. -/
theorem fw_cert_aux {d k : ℕ} (hd : 42 ≤ d) (hd' : d ≤ 99) (hk : 3 ≤ k) (hk' : k ≤ d) :
    1.1421 * T d ≤ Bfw d k := by
  interval_cases d
  · exact FWCert.T.D42.fw_cert_D42 hk hk'
  · exact FWCert.T.D43.fw_cert_D43 hk hk'
  · exact FWCert.T.D44.fw_cert_D44 hk hk'
  · exact FWCert.T.D45.fw_cert_D45 hk hk'
  · exact FWCert.T.D46.fw_cert_D46 hk hk'
  · exact FWCert.T.D47.fw_cert_D47 hk hk'
  · exact FWCert.T.D48.fw_cert_D48 hk hk'
  · exact FWCert.T.D49.fw_cert_D49 hk hk'
  · exact FWCert.T.D50.fw_cert_D50 hk hk'
  · exact FWCert.T.D51.fw_cert_D51 hk hk'
  · exact FWCert.T.D52.fw_cert_D52 hk hk'
  · exact FWCert.T.D53.fw_cert_D53 hk hk'
  · exact FWCert.T.D54.fw_cert_D54 hk hk'
  · exact FWCert.T.D55.fw_cert_D55 hk hk'
  · exact FWCert.T.D56.fw_cert_D56 hk hk'
  · exact FWCert.T.D57.fw_cert_D57 hk hk'
  · exact FWCert.T.D58.fw_cert_D58 hk hk'
  · exact FWCert.T.D59.fw_cert_D59 hk hk'
  · exact FWCert.T.D60.fw_cert_D60 hk hk'
  · exact FWCert.T.D61.fw_cert_D61 hk hk'
  · exact FWCert.T.D62.fw_cert_D62 hk hk'
  · exact FWCert.T.D63.fw_cert_D63 hk hk'
  · exact FWCert.T.D64.fw_cert_D64 hk hk'
  · exact FWCert.T.D65.fw_cert_D65 hk hk'
  · exact FWCert.T.D66.fw_cert_D66 hk hk'
  · exact FWCert.T.D67.fw_cert_D67 hk hk'
  · exact FWCert.T.D68.fw_cert_D68 hk hk'
  · exact FWCert.T.D69.fw_cert_D69 hk hk'
  · exact FWCert.T.D70.fw_cert_D70 hk hk'
  · exact FWCert.T.D71.fw_cert_D71 hk hk'
  · exact FWCert.T.D72.fw_cert_D72 hk hk'
  · exact FWCert.T.D73.fw_cert_D73 hk hk'
  · exact FWCert.T.D74.fw_cert_D74 hk hk'
  · exact FWCert.T.D75.fw_cert_D75 hk hk'
  · exact FWCert.T.D76.fw_cert_D76 hk hk'
  · exact FWCert.T.D77.fw_cert_D77 hk hk'
  · exact FWCert.T.D78.fw_cert_D78 hk hk'
  · exact FWCert.T.D79.fw_cert_D79 hk hk'
  · exact FWCert.T.D80.fw_cert_D80 hk hk'
  · exact FWCert.T.D81.fw_cert_D81 hk hk'
  · exact FWCert.T.D82.fw_cert_D82 hk hk'
  · exact FWCert.T.D83.fw_cert_D83 hk hk'
  · exact FWCert.T.D84.fw_cert_D84 hk hk'
  · exact FWCert.T.D85.fw_cert_D85 hk hk'
  · exact FWCert.T.D86.fw_cert_D86 hk hk'
  · exact FWCert.T.D87.fw_cert_D87 hk hk'
  · exact FWCert.T.D88.fw_cert_D88 hk hk'
  · exact FWCert.T.D89.fw_cert_D89 hk hk'
  · exact FWCert.T.D90.fw_cert_D90 hk hk'
  · exact FWCert.T.D91.fw_cert_D91 hk hk'
  · exact FWCert.T.D92.fw_cert_D92 hk hk'
  · exact FWCert.T.D93.fw_cert_D93 hk hk'
  · exact FWCert.T.D94.fw_cert_D94 hk hk'
  · exact FWCert.T.D95.fw_cert_D95 hk hk'
  · exact FWCert.T.D96.fw_cert_D96 hk hk'
  · exact FWCert.T.D97.fw_cert_D97 hk hk'
  · exact FWCert.T.D98.fw_cert_D98 hk hk'
  · exact FWCert.T.D99.fw_cert_D99 hk hk'

end Sausage.AllD
