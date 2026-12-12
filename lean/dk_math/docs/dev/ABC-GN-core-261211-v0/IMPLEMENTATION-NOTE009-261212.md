# NOTE-009 — Balance Calibration

## A・B

`GNUniformCalibration.lean` は既存の幾何和を使い、指数 n≥1 で GN を c^(n−1) と n c^(n−1) の間に挟む。正入力では対数により return slack が [0, log n] に入る。奇素数 p では exceptional support の対数も [0, log p] に入る。既存の質量恒等式から、残差は (p−1)g + ((p−1)−ρ)R + Ret−X に等しい。ρ=(p−1)(1+ε) では ABC の gap に対する誤差の絶対値が log p 以下となる。Ret と X の符号は既存の exact calibration correction と一致する。

固定奇素数 p で全正 Triple に共通する残差上界と `ABCBoundAt ε` は任意の実数 ε について同値となる。gap 側から残差側へは定数を (p−1)C+log p に移し、逆向きには (C+log p)/(p−1) を用いる。p=3 に固定した全正 ε の形は `ABCConjecture` と同値である。

## C2・C1

`GNCalibrationDepthFrontier.lean` は、a=1 から始めて b=1 を保ちながら既存の一意 lift を有限帰納で反復する。任意の K で非例外素数 7 の付値が K+1 以上になる三次 GN の正 Triple が存在する。従って入力に依存しない固定 depth cap は成立しない。この族では元の radical も変化するため、一様 calibration の可否はこの定理から決まらない。

出力の square tail が B·rad(ab) 以下なら、既存の gap 恒等式により、ε≥0 の残差は (p−1)log B+log p 以下となる。square tail が B 以下の場合と、出力が squarefree の場合も公開した。これらはそれぞれの入力条件を満たす族での評価である。

## D

深さ 2 以上の有限層を K 以下と K 超に分ける。浅い反復層は各層が第一層以下で、層数は最大 K−1 である。第一層を合わせると M≤K·S+Tail となる。全正 Triple に共通する support と tail の affine 上界があり、Kσ+τ≤(p−1)(1+ε) なら、定数 max(0,K·Cs+Ct) を使って ABCBoundAt ε を得る。必要な二つの一様算術評価は未証明である。既存の有限族・平均評価はこの仮定の供給には用いていない。

normalized residual の指数間比較、交換による slack の改善、非選択 digit での正確な停止深さは追加項目として残した。

## 回帰と検証

三次 GN の 7 と 21 に対し、exceptional support、質量 log 7、return slack の log(7/4) と log(21/16) を確認した。既存の digit 4 の回帰を維持し、深さ 2 の根 29 からの一意 lift と任意深さの存在を検査した。正・負・零の gap を既存の三例から正確な残差式へ移し、指数 1、squarefree の上界、固定指数での定数量化順も検査した。

`lean-build.sh --agent --check` による最終の焦点・公開入口・統合ビルドは 12,540 ジョブ、エラー・警告とも 0 件で成功した。NOTE-009 の 24 件と既存 190 件の公理監査を通過した。
