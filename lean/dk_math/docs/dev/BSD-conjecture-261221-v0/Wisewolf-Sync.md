# DkMath 研究ワークスペース同期マニュアル

第1版｜Linux・WSL / Bash・Git・GNU sha256sum

正本は研究者のローカルリポジトリ。賢狼側は復元可能な複製とする。初回は完全版、以後は増分 bundle でコミットを送り、研究成果はメール形式のパッチで返す。GitHub への接続は不要。

## 1. 同期の約束

- 同期済みとは、受信側の同期用ブランチの HEAD が送信対象 SHA と一致し、送信側がその報告を確認した状態。Lean 検証の成否とは別に記録する。
- 未確認の送信は一度に1件。送信中に正本が進んでも、受領した SHA までしか同期位置を進めない。
- bundle はコミット済みの内容だけを運ぶ。未追跡ファイル、未コミット変更、外部依存、LFS 実体、サブモジュールの中身は別管理。完全版には削除済みの機密情報も履歴として残り得る。共有前に確認する。
- 以下は各端末で順に実行する。エラーや照合不一致で停止し、次の節に進まない。専用の Bash セッションを使う。

## 2. 送信側の準備

正本の Git 作業ツリーで実行。保管庫はリポジトリ外に置く。新しいシェルでは毎回この設定を読み直す。

```bash
set -eu
B=feat/BSD-conjecture-261221-v0
R=refs/sync/wisewolf
S="$HOME/wisewolf-sync"
mkdir -p "$S"/{base,updates,patches}
git status --short
git rev-parse --verify "refs/heads/$B"
```

**今回のように初回転送が完了済みの場合** は、受信側に `git rev-parse HEAD` で再確認してもらう。以下の既知の SHA と一致し、同期参照がまだ存在しない場合だけ初期登録する。既存の完全版とハッシュも保管し、次は第3節の増分を選ぶ。

```bash
A=01b584d95fdd0063e5224321322d8b05951a4d4d
git merge-base --is-ancestor "$A" "refs/heads/$B"
git update-ref "$R" "$A" ''
```

## 3. 送信ファイルを作る

次のどちらか一方を実行する。完全版を作り直す場合も古い世代は復元確認まで残す。

### 初回・新しい完全版

```bash
D="$S/base"
OLD=$(git rev-parse --verify -q "$R" || true)
BASE=none
```

### 通常の増分

```bash
D="$S/updates"
OLD=$(git rev-parse --verify "$R")
BASE=$OLD
```

### 共通の作成処理

ファイル名に送信先のコミット SHA を使う。差分なしなら送信不要。履歴が分岐していたら第7節へ。

```bash
T=$(git rev-parse --verify "refs/heads/$B")
F="dkmath-$T.bundle"
test ! -e "$D/$F"
if [ "$BASE" = none ]; then
  git bundle create "$D/$F" "refs/heads/$B"
else
  if [ "$BASE" = "$T" ]; then echo '差分なし'; exit 0; fi
  git merge-base --is-ancestor "$BASE" "$T"
  git bundle create "$D/$F" "$BASE..refs/heads/$B"
fi
test "$(git bundle list-heads "$D/$F" "refs/heads/$B" | cut -d' ' -f1)" = "$T"
(cd "$D" && sha256sum "$F" > "$F.sha256")
printf 'branch=%s\nbase=%s\ntarget=%s\nprevious=%s\n' "$B" "$BASE" "$T" "$OLD" | tee "$D/$F.meta"
```

保管庫の `.bundle` と `.bundle.sha256` を添付し、`.meta` の内容を本文に貼る。SHA256 は破損検出用であり送信者の認証ではない。

**依頼文例**

> 添付した DkMath bundle をローカルで検証してください。完全版なら新規 clone、増分なら base と現在の同期 HEAD の一致を確認し、fast-forward のみで取り込んでください。作業中の変更は破棄しないでください。完了後にブランチ、変更前後の SHA、照合結果、作業ツリーの状態を報告してください。失敗時は同期を止めてください。

## 4. 受信側で検証・復元する

添付先と復元先は環境に合わせる。以下の `T` と `BASE` は送信者の本文から転記する。完全版の `BASE` は `none`。

```bash
set -eu
B=feat/BSD-conjecture-261221-v0
T='送信先の40桁SHAに置換'
BASE='基準SHAまたはnoneに置換'
W=/mnt/data/research
cd /mnt/data
F="dkmath-$T.bundle"
P="$PWD/$F"
test "$(sha256sum "$F" | cut -d' ' -f1)" = "$(awk 'NR==1{print $1}' "$F.sha256")"
test "$(git bundle list-heads "$P" "refs/heads/$B" | cut -d' ' -f1)" = "$T"
if [ "$BASE" = none ]; then
  test ! -e "$W"
  git clone -b "$B" "$P" "$W"
  cd "$W"
  git bundle verify "$P"
else
  cd "$W"
  test "$(git branch --show-current)" = "$B"
  test -z "$(git status --porcelain)"
  test "$(git rev-parse HEAD)" = "$BASE"
  git bundle verify "$P"
  git fetch --no-tags "$P" "refs/heads/$B"
  test "$(git rev-parse FETCH_HEAD)" = "$T"
  git merge --ff-only FETCH_HEAD
fi
test "$(git rev-parse HEAD)" = "$T"
test -z "$(git status --porcelain)"
git branch --show-current
git rev-parse HEAD
```

既存の `dkmath.bundle` を再利用する場合は `F` を実名に変更する。完全版の復元先が存在する場合は別の空きパスを選ぶ。成功時だけ `ACK branch=… base=… target=… sha256=OK clean=yes` を返す。

## 5. 送信側で同期位置を確定する

第2節の設定を使う。`D` は送ったファイルの保管先。受領報告の branch と base も `.meta` と照合する。以下は保存済みの旧値から変更するため、別作業で同期位置が進んでいた場合は更新に失敗する。

```bash
D="$S/updates"  # 完全版なら "$S/base"
ACK='受領報告のtargetに置換'
M="$D/dkmath-$ACK.bundle.meta"
test "$(sed -n 's/^target=//p' "$M")" = "$ACK"
test "$(sed -n 's/^branch=//p' "$M")" = "$B"
OLD=$(sed -n 's/^previous=//p' "$M")
git update-ref "$R" "$ACK" "$OLD"
git rev-parse "$R"
```

## 6. 賢狼から研究成果を返す

同期ブランチを変更しないよう、受信側で別の作業ツリーを作る。例では新規の作業名を使う。既存名の再利用は避ける。

```bash
cd /mnt/data/research
A=$(git rev-parse HEAD)
git worktree add -b wisewolf/pendulum /mnt/data/pendulum "$A"
cd /mnt/data/pendulum
```

編集後、対象ファイルだけを `git add` し、差分確認後にコミットする。著者名とメールは合意したものを使う。直線的なコミット列を前提とし、マージコミットを含めない。

```bash
git diff --cached --check
git diff --cached --stat
git commit -m 'feat: add pendulum research lemmas'
git format-patch --binary --stdout "$A..HEAD" > /mnt/data/pendulum.patch
```

パッチに基準 SHA と検証状況を添えて返す。送信者は `pendulum.patch` を保管庫の `patches/` に保存し、正本ではなくレビュー用ブランチで適用する。

```bash
test -z "$(git status --porcelain)"
git switch -c review/pendulum "$B"
git apply --stat "$S/patches/pendulum.patch"
git am --3way "$S/patches/pendulum.patch"
git diff --stat "$B..HEAD"
```

競合時は解決して `git am --continue`、取り消すなら `git am --abort`。Lean 検証とレビュー後に正本へ統合し、第3節から再送する。パッチ適用後はコミット SHA が変わり得るので、返却パッチだけでは同期参照を進めない。

## 7. 障害復旧と世代管理

| 状況 | 対処 |
|---|---|
| SHA256 不一致 | 取り込まず、同じファイルとハッシュを再送する。 |
| 受領報告が消失 | 受信側 HEAD を再照合する。すでに target なら再適用せず ACK を再発行する。 |
| 作業ツリーが汚れている | 作業を退避・返却してから再開する。強制リセットはしない。 |
| 前提コミット不足 | 完全版から `.meta` の base → target を順にたどって増分を適用する。 |
| rebase・強制更新後 | 新しい完全版を別ディレクトリに復元し、照合後に同期参照を更新する。 |
| 実行環境が消失 | 保管済み完全版と増分列を再添付するか、最新の完全版を作り直す。 |
| 同名の送信ファイルがある | 再送なら既存ファイルを使う。作成失敗なら不完全な一式を別名で退避して再作成する。 |

復旧時に過去の増分を再生しても、送信側の同期参照は巻き戻さない。最新の確認地点まで復元してから通常同期に戻る。増分列が長くなったら新しい完全版を作り、別ディレクトリで復元試験をしてから旧世代を整理する。
