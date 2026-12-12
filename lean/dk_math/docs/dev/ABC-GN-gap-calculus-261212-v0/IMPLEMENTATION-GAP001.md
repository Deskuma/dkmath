# GAP-001 実装報告

2026-12-13

## 共通核

`DkMath.Lib.Gap.Basic` の `GapStructure a b` は非負な不足量と均衡式を保持する。Nat では `ofNatLE` が減算の前提を保持し、Real では `ofRealLE` が差の非負性を保持する。固定した端点では加法の消去則で不足量が一意になる。合成、恒等律、結合律、零点と狭義不等式、下界からの `improve` を共通化した。Real の `signedDefect` は符号付きの差として定義した。

`GapDecomposition` は有限型で成分を添字付けする。全成分が零であることと総不足が零であることを対応させ、一成分の正値性や成分別の下界を元の不等式に反映する。一意なのは総不足である。

`DkMath.Lib.Gap.CosmicBridge` の `powerGap` は `add_pow_eq_mul_GTail_one_add_gap` を直接使う。指数 0 も既存定理の規約で扱える。 `completionGap` は既存の `completionDefect_add_cofactor` を使う。

## 三点配置

`cubic_three_distance_dvd` は既存の `cubic_three_dvd` を三つの距離に特殊化する。既存の係数 4 の定理もこの補題を使う。隣接距離を r,s、幅を H、積を V=rsH とする。`cubicThreeGap` は 4m から H³ までの不足を H(r−s)² と 4(V−m) に分ける。絶対差は二方向の Nat 減算の和で表す。零点はそれぞれ r=s と V=m である。

三次 GN の奇数性と V の偶数性を ZMod 2 で確認した。V=mk の正の商 k は偶数なので 2m≤V。従って算術成分は 4m 以上になり、成分別の `improve` により `cubic_three_spacing_eight` を得る。(1,2,3,1) で等号が成立する。

`calibrationCutoffGap` は既存の深さ切断等式と浅層上界を使い、K≥1 で浅層不足を Real の型付き不足として返す。

## 範囲

検証結果は [validation-gap001.txt](evidence/validation-gap001.txt) を参照。部分補填の専用コンストラクタと深さ切断の成分別インターフェースは追加していない。係数 8 の結果は共通 modulus を持つ三点の配置を制約する。整数 ABC の有限例外性は未解決。
