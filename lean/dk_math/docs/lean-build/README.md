# Lean ビルドの Agent モード

`lean/dk_math` で実行する。Python 3 と Unix のファイルロック機能が必要。
`--agent` は先頭に指定する。

```bash
./lean-build.sh --agent DkMath.Petal.Anchor
```

ビルド中は出力せず、終了時に次の5行だけを表示する。

```text
STATUS=SUCCESS
EXIT_CODE=0
ELAPSED=7.60s
ERRORS=0
WARNINGS=0
```

失敗時は `STATUS=FAILED` となり、Lake の終了コードをそのまま返す。
シグナル終了は `128 + シグナル番号` とする。
失敗時または警告がある場合は `LOG=<完全ログの絶対パス>` も表示する。
警告があっても、ビルドの成否は Lake の終了コードで判定する。

標準出力・標準エラーは、依存ライブラリの診断も含めてすべて
`__build.log` に保存する。過去2回分は `__build.log.1`、`__build.log.2`。
Agent モードではテスト・詳細確認も同じログに保存する。

必要な診断だけを後から取得できる。

```bash
./lean-build.sh --agent --errors
./lean-build.sh --agent --errors --limit 3 --max-lines 60
./lean-build.sh --agent --warnings
```

未解決ゴールなどの複数行本文を保持し、既定で最大5診断・80行、
各行最大1000文字に制限する。省略時はその旨とログ位置を表示する。
表示上の ANSI 制御列は除去する。完全な本文はログに残る。
`ERRORS`・`WARNINGS` は認識した診断ヘッダーの件数であり、
Lake の集約エラーも含む。任意の外部ツールの独自形式までは解析しない。
診断がない失敗では `LOG` を参照する。

```bash
./lean-build.sh --agent --test
./lean-build.sh --agent --check DkMath.Petal.Anchor
./lean-build.sh --agent --help
./lean-build.sh --agent -- DkMath.Petal.Anchor
```

`--test` / `-T` は `lake test`、`--check` / `-C` は詳細な `lake build` を実行する。
その他の引数は引数境界を保持して Lake に渡す。
Agent オプションと同名の Lake 引数は `--` より後ろに置く。

Agent 同士の同時実行は `.build-agent/build.lock` で防ぎ、競合時には
`STATUS=BUSY` と終了コード75を返す。診断参照も実行中は同じ扱いとなる。
このロックは従来モードや直接起動した Lake には適用されない。
診断参照・ヘルプではビルドやログ世代交代を行わない。

実装範囲は同期ビルド・最小出力・完全ログ保存・診断取得。
[実装計画](implementation-plan.md) にある非同期ジョブ管理、状態照会、
JSON、履歴等は将来の拡張案であり、今回の実装には含まない。
`--agent` を指定しない呼び出しは従来の処理をそのまま実行する。

検証:

```bash
python3 scripts/test-lean-build-agent.py
bash -n lean-build.sh
```
