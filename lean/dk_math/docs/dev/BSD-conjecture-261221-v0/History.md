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
