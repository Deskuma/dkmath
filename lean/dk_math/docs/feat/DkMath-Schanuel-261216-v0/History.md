# History of feat/DkMath-Schanuel-261216-v0

cid: 6b20eaf0-3858-83e8-a7d2-73be6f00fd1e

## 2026-12-16

### 標数ゼロの微分判定

* `DifferentialCriterion` では任意の標数ゼロの体拡大と任意の添字族を扱う。
  多項式環からその分数体への局所化と、超越基底上の分離拡大を使って形式的滑らかさを得た。
  Jacobi–Zariski 完全列の単射により独立な変数の微分は体へ移しても独立である。
* 逆に独立な微分族の座標を線形写像で指定すると、各座標を分離する導分を作れる。
  係数体上の導分が代数的な元で消えることは最小多項式の分離性から従う。
  これにより `algebraicIndependent_iff_differential` を証明した。
* 以降の検証は `lean/dk_math` で実施。各段階で
  `./lean-build.sh --agent DkMathTest.Schanuel` を実行し、各モジュールの定理と公理を
  `Lean.collectAxioms` で監査する。許容する公理は `propext`、`Classical.choice`、`Quot.sound`。
  初回は代数的元と任意の座標値を検査し、エラー・警告 0 件で成功した。
