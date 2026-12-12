# DkMath — ABC × GN Core Research

※この文書は以下と同じである。
　実装後に結果をここに書き残す。

[Instructions 000](Instructions-000.md)

## IMPLEMENTATION NOTE-001 / 002

基準日：2026-12-11

Repository: `Deskuma/dkmath`

Branch: `dev/ABC-GN-core-261211-v0`

Base commit: `db9158c5800ceee8903ec464f916a52d51a2bc64`

Working directory: `lean/dk_math/`

## 1. 背景と研究目的

PR #121 により、DkMath に残っていた既知の5件の sorry と、それらに依存する旧研究経路の整理が完了した。Lean CI も成功し、develop へマージ済みである。

これより、新しい研究章として ABC 予想を中心とした数学研究を開始する。

今回の研究は、ABC 予想の既存の証明主張を無批判に採用することや、予想の形式的な宣言だけを完成させることを目的としない。

DkMath の宇宙式、GN、GTail、Primitive support、radical、valuation、Kummer carry などの既存資産を利用し、ABC 予想の背後にある数学的構造を抽出することが目的である。

将来的には Mason–Stothers の多項式版 ABC 定理との比較も行う。

今回の実装範囲は NOTE-001 / 002 とする。

## 2. NOTE-001 — ABC 公理・依存関係の監査

ABC パッケージおよびその依存先を調査する。

特に以下を確認すること。

- 独自 axiom の宣言
- sorry、admit、sorryAx への依存
- 未完成の数学的主張を供給する placeholder
- 独自公理に推移的に依存する theorem
- 独自公理に依存しない証明済み theorem
- ABC 研究領域外からの参照
- 既存の公理監査・依存監査機構

調査の起点：

- `DkMath/ABC.lean`
- `DkMath/ABC/Main.lean`
- `DkMath/ABC/ABCMainTheorem.lean`
- `DkMath/ABC/Rad.lean`
- `DkMath/ABC/Basic.lean`
- `DkMath/ABC/SquareTailGapIdentity.lean`
- `DkMath/ABC/ABCEpsilonIdentity.lean`
- `DkMath/ABC/GNQualityExcessBridge.lean`
- `DkMath/ABC/ABCEpsilonSlopeBridge.lean`
- `DkMathTest/` 内の関連監査

最新ソースで確認済みの問題：

`DkMath/ABC/ABCMainTheorem.lean` に `abc_main_axiom` が存在する。

`abc_main` は、この独自公理を直接利用する theorem である。

また `K_eps` は実際の ABC 定数ではなく、固定値 2 を返す placeholder である。

これら以外にも独自公理が残っている可能性があるため、実際のソースから網羅的に調査すること。

単なる文字列検索ではなく、可能な限り Lean の宣言単位の公理依存を調べること。コメントや歴史的研究記録は実際の未完成証明と区別する。

監査結果を次の分類で記録する。

| 分類            | 意味                                     |
| --------------- | ---------------------------------------- |
| PROVEN          | 独自公理に依存しない証明済み定理         |
| CONDITIONAL     | 明示的な数学的仮定を受け取る健全な定理   |
| AXIOM-DEPENDENT | 独自公理に推移的に依存する宣言           |
| PLACEHOLDER     | 数学的な供給能力を持たない仮定数・仮実装 |
| FRONTIER        | 未証明の研究命題                         |
| FALSE-TARGET    | 反例が存在する旧研究命題                 |

分類は実際の依存関係と命題内容に基づくこと。

## 3. NOTE-002 — ABCConjecture の正規定義

ABC 予想を独自公理ではなく、通常の Prop として定義する。

数学的仕様：

任意の実数 ε > 0 に対し、K ≥ 1 が存在し、正の自然数 a, b, c が a + b = c および Coprime a b を満たすならば、

c ≤ K · rad(abc)^(1 + ε)

が成立する。

Lean API の設計候補：

```
def ABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ a b c : ℕ,
        0 < a →
        0 < b →
        a + b = c →
        Nat.Coprime a b →
        (c : ℝ) ≤
          K * (rad (a * b * c) : ℝ) ^ (1 + ε)
```

これは設計案であり、既存の定義・名前空間・Triple API に適合させること。

既に同等の定義が存在する場合は重複実装せず、正規 API を選択する。

必要に応じて、固定された ε に対する命題 `ABCBoundAt` などを分離してもよい。

### 3.1 明示的な仮定への移行

旧 `abc_main_axiom` を撤去する。

旧 `abc_main` に相当する API が必要な場合は、`hABC : ABCConjecture` を明示的に受け取る theorem として再構成する。

概念例：

```
theorem abc_main_of_conjecture
    (hABC : ABCConjecture)
    (ε : ℝ) (hε : 0 < ε) :
    ... :=
  hABC ε hε
```

旧呼び出し側についても、必要な仮定を明示して輸送する。

未証明の主張を別の独自公理、強すぎる typeclass、隠れた instance などへ移動することは禁止する。

### 3.2 K_eps の整理

固定値 2 を返す `K_eps` の利用状況を調査する。

数学的意味を持たない placeholder であり、不要なら撤去する。

必要な場合は、ABCConjecture の明示的な証明を入力として定数の存在から witness を選択する正規 API に変更する。

定数 2 が一般の ABC 定数として有効であるとは主張しない。

### 3.3 正値条件と Triple API

旧 ABC 命題と新しい標準的な正整数版命題の違いを調査する。

既存の `rad 0` の定義や自然数の境界条件を確認し、a = 0、b = 0 の場合を混同しないこと。

正整数三つ組による定義と、既存の `Triple` を使用した命題との同値を、可能な範囲で証明する。

既存 `Triple` に正値条件が含まれていない場合は、適切な仮定を明示する。既存構造体の意味を無断で変更しないこと。

## 4. 既存研究資産の保存

特に次の数学的成果を維持すること。

- radical と素因数の多重度の分離
- square-tail 分解
- valuation excess
- ABC quality
- intrinsic epsilon
- GN support / depth / pressure
- GN balance calibration
- 既存の有限計数・合同式・付値評価

例えば既存の `ABCEpsilonIdentity.lean` には、ABC gap と valuation excess の関係、および quality と intrinsic epsilon の関係が実装されている。

これらは ABC 予想自体を仮定せずに成立する恒等式として重要である。

今回の公理整理によって、証明済みの数学を不必要に削除したり、条件付き命題へ後退させたりしないこと。

旧 API を撤去する場合は、その依存先と理由を記録する。

## 5. 実装上の制約

- 新しい sorry、admit、独自 axiom を導入しない。
- ABC 予想を既知の証明済み定理として利用しない。
- 未証明の命題を True に置き換えない。
- 矛盾する仮定を追加するだけの形式的な証明を作らない。
- 密度ゼロと有限例外を混同しない。
- 平均評価から一様評価が従うとは仮定しない。
- 既存定理を再利用し、不要な重複を避ける。
- 既存の FLT、Legendre、CF2D その他の研究成果を変更しない。
- ABC 以外の領域に独自公理が見つかった場合は記録し、無関係な大規模変更へ発展させない。

今回の作業を際限なく拡張しないこと。

安全に移行できない依存経路が見つかった場合は、その障害を具体的に記録して報告する。

## 6. 検証

変更対象の焦点ビルドを行った後、以下を実行する。

```
lake build DkMath.ABC
lake build DkMath DkMath.FLT DkMath.Lib DkMathTest
```

既存の監査機構を再利用し、必要に応じて ABC 専用の回帰・公理監査を追加する。

主要公開定理について `#print axioms` または既存のプログラム的依存監査を行う。

原則的な許容公理：

- `propext`
- `Classical.choice`
- `Quot.sound`

その他の依存が出現した場合は、その由来と意味を調査して報告すること。

ABCConjecture を明示的な引数として受け取る theorem は、ABC 予想の証明そのものではないことを確認する。

実行していない検証を成功済みと報告しない。

## 7. 実装報告

既存の研究文書の配置規則を確認し、以下を目安に記録する。

```
docs/dev/ABC-GN-core-261211-v0/
    IMPLEMENTATION-NOTE001-261211.md
    IMPLEMENTATION-NOTE002-261211.md
    evidence/
        validation-note001-002.txt
```

報告内容：

1. 調査した独自公理と依存先の一覧
2. 撤去・変更・維持した宣言
3. 新しい ABCConjecture の正確な Lean 型
4. 追加した同値定理と公開 API
5. 既存の証明済み Core への影響
6. ビルド結果、公理監査結果
7. 残った未証明の数学的命題
8. 次の研究に利用可能な既存定理
9. NOTE-003 への接続案

## 8. 完了条件

NOTE-001 / 002 の完了とは、ABC 予想の証明完了ではない。

ABC 予想を独立した研究命題として扱い、それに依存しない数学的成果と、明示的に仮定する条件付き成果を区別できる状態を意味する。

今回の成果を基盤として、次回は SquareTail・Primitive support・intrinsic epsilon の同値構造を整理し、その後 Mason–Stothers の多項式版 ABC へ進む。

まず現在のソースを調査し、既存資産を尊重した最小限の変更で実装を開始せよ。
