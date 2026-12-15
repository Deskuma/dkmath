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

### 生成体の階数と指数差分の欠損

* `rank_differential_eq_trdeg` は任意集合で成立する。中間体の超越基底を拡大体へ
  写した微分族が、元の生成元の微分の張る空間の基底になることを示した。
* `expGap_rank_le_trdeg` と既存の有理次元上界から、欠損ゼロならシャヌエルの下界が従う。
  各点で入力または指数値の微分が消えれば逆向きも成立する。特に各点でどちらかが
  代数的なら、予想を仮定して欠損ゼロを導ける。一般の階数保存は仮説のままである。
* 両モジュールとテストのビルド・公理監査に成功。エラー・警告 0 件。

### 定数と導分の行列式

* `unitHalfTurn_bound_iff` は集合 {1, iπ} での下界と実数 e, π の代数的独立性の同値。
  `defect_unitHalfTurn_iff_real` と `algebraicIndependent_pair_iff_det` で同じ問題を
  2 本の導分の存在に移せる。導分は代数的なもので、連続性の仮定はない。
* `SchanuelConjecture.logarithms` は指数値が代数的な任意の有理線形独立族を扱う。
  既存の半周・素数対数族を使い、π と全素数の実対数の同時独立性を予想から導いた。
* 実数版、行列式、素数部分族のテストと公理監査に成功。エラー・警告 0 件。
