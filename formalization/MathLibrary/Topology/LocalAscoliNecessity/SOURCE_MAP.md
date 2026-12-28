# 《点集拓扑》局部 Arzelà–Ascoli 必要性

固定教材对象为第166章命题166.1（第16–30行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核成果
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整文件逐字一致。
整文件 SHA-256 `aab8d1ea9fad6da8de58d0632be48ba21d666293e1b7f3649162106608796c49`；
原设定、条件及完整命题7–30行 SHA-256
`1bd71d17027e3dee9d17da9adde05c12c25546c093c8838fb883d328c5be3de9`；
原命题及证明16–30行 SHA-256
`4cdeb29b1c404886173d2dd9ec70302491196cabcb189ca341cdadb2006bc9f1`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-5a3a8242d4a970d8](../../../source-anchors/book-point-set-topology/16601-local-ascoli-necessity.md)。

## 完整数学语义

[Lean模块](../LocalAscoliNecessity.lean) 实际复用已核验的
[165.1](../CompactOpenUniformNeighborhood.lean) SHA-256
`d411c170cbd74c4d3bacd52dd947478960c61781e3c671ef607b9cecd1904c84`、
[165.2原指定级数度量](../CompactOpenSeriesMetric.lean) SHA-256
`067103db34c0596430c59ecf0e97881342122f8f2bd66086e505081fc9c195c4`。
实际字节及稳定页匹配，隔离中一并编译。
不依赖165.3完备性；必要性本来不需完全性。

* `equicontinuous_iff_open_neighborhood` 精确建立教材逐点定义与标准
  `Equicontinuous` 等价：对任意点和正阈值，只须一个开邻域同时控制整个实际
  函数族，不误认成全空间一致等度连续。
* 主定理 `compactClosure_necessary` 对真实紧开闭包紧的函数族证明两个结论。
  固定点求值连续，故闭包的取值集紧且闭；原取值集闭包包含于该紧集中，
  因而紧。对于等度连续，借助局部紧源的标准联合求值连续性，在实际乘积
  函数空间×源空间中构造两点值距离小于 ε 的真实开集，包含紧函数族闭包×单点。
  直接使用已有广义管状引理得到全族共用的一个含该点的开邻域。
  这是教材有限中心法的完整等价证明，不重复一般紧性或求值理论。
* `seriesMetric_compactClosure_necessary` 使用165.2原指定级数度量与紧开拓扑
  的定义性相同，精确得到对指定真实度量闭包紧的原命题，
  而不是另设兼容度量；不假设目标完全、源Σ紧或函数族非空。

已有Mathlib一般 Ascoli 充分性及上述管状、连续求值、等度连续判据直接复用，
未找到这一必要性完整直接声明。一个原编号完整对象、2公开主锚、1公开支持。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离实际1799 jobs构建通过，无源警告；四外部实义例核验指定原度量及教材显式
两个条件、两条件分别、实数单函数族特例。verify_sources.py 核验精确源码、
源锚及3公开声明实际公理，仅标准三公理。
Math Workspace 依赖完整 lean verify/capture/build/coverage/dependencies 正常，
3匹配/current/build-passed、5锚声明（含两依赖）、0未知/漂移。
联合正式书域16501、16502、16601扫描零错误，因跨章间距产生
chapter-gap 1个警告（16601联合issueCount=1）；单独新页16601实际
bookKey=book-point-set-topology、chapter=16601、issueCount=0，零结构错误警告。
如实保留跨章间距，不调整前批、共享配置或旧结构冲突。

仅独立本地四工件，不提交推送、不修改教材或受限范围。
