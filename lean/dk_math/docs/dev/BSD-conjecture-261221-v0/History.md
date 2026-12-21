# BSD 会話の形式化記録

2026-12-21　会話 cid `6b274865-4eac-83ec-9b9a-9bb40f116a9f`

各段階で `lean/dk_math` から `./lean-build.sh --agent DkMathTest.BSD` を実行した。
このテストは対象モジュールの定理と公理を列挙し、依存公理を
`propext`、`Classical.choice`、`Quot.sound` に限定する。

## 01　GAP-001〜006

- `Lib.Cosmic.Gap.Basic` で既存の `CosmicFormula.GTail` から Body を引く等式を導出。
  多項式の積、合成、反復、尺度変換、原点重複度、一般の中心での分解と指数の一意性を証明。
- `Lib.Cosmic.Gap.Euler` で反復作用の係数公式と `gap_observation` を証明。
  微分値は係数環の元なので、自然数への逆向きの識別には標数零を使用した。
- テストと公理検査に成功。次数 0 の原点評価、次数 13 の重複度、次数 5 の第 3 モーメントを確認。

## 02　GAP-007〜010

- `BSD.Observation` の KUS は自然数の評価値と整数係数多項式を保持する。
  可視係数がともに 0 でも、保持される構造から次数を識別できる。
- `Lib.Cosmic.Gap.Hasse` は Hasse 微分と二項係数、GTail と Taylor 展開の尾部を同定。
  `final_remainder` は最後の一項を取り出す。標数 5 で通常微分が消え、第 5 Hasse 微分が 1 になる例を検査。
- `Lib.Cosmic.Gap.Moment` は任意の多項式のモーメントを導出。
  `Nat.ofDigits X` による桁多項式は基数代入で元の数、1 の代入で桁和を返す。
- テストと公理検査に成功。

## 03　GAP-011〜012

- `DkMath.Lib.Cosmic.Gap.series_normal_form` は非零形式冪級数から冪因子を抽出する。
- `Analytic` で Taylor 形式冪級数と解析的消失次数の一致を無限次数を含めて証明。
  非消失因子の局所分解から、対数微分の極限、正規化した関数の極限と Taylor 係数の一致を導出。
  対数微分の極限から次数を戻す向きには有限次数が必要。
- 3 位の零点と恒等零の無限次数をテスト。公理検査に成功。
