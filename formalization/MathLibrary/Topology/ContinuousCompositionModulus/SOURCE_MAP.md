# 《点集拓扑》紧度量空间一致距离下的复合估计

固定教材对象：第169章命题169.1（第21–37行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格第二轮独立审核成果
`math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿整文件逐字一致。
整文件 SHA-256 `0f30fbf982e13c81b54bd93e08f313dfe8dad5c37c0f74530d033ae19d1d53c2`，
一致距离及连续模到命题第7–37行 SHA-256 `c408cb5a364441c4bdcb8d4b76ed8282e8e45360ad5398f997f84676bce7642a`，
完整命题21–37行 SHA-256 `d289817b9dac082ab96a482abc520b7eb60ffd7d70f8b30dbdafd7c3c1a2ec48`。
[精确来源索引](SOURCE_INDEX.jsonl)；[稳定锚 h-3771940ea1b7b8d2](../../../source-anchors/book-point-set-topology/16901-continuous-composition-modulus.md)。

## 数学语义

[Lean模块](../ContinuousCompositionModulus.lean) 直接复用 Mathlib
紧域连续映射的实际一致距离（`ContinuousMap.instMetricSpace`）。
外部内核例用紧空间极值定理与 `ContinuousMap.dist_le_iff_of_nonempty`、`dist_apply_le_dist`
验证该距离确实等于某个点上的距离最大值，和原文 D 定义一致。

* `modulus f t`：实际实数上确界，取遍输入距离不超过 t 的所有点对，输出距离为集合元素。
  私有 `modulus_bdd` 给实际有界性，`modulus_le` 给上界判据。
* `modulus_nonneg`、`dist_le_modulus`、`modulus_mono`、`modulus_zero`：
  证明实际连续模非负、控制每个合格点对、单调、在零处为零。
* `modulus_tendsto_zero`：真实正侧趋零，由紧域 Heine–Cantor 得到 ε/2 一致连续界，
  再对实际上确界取界，不以假设取代连续。
* `dist_comp_le`：完整原式，先用点对距离三角不等式，再以两映射一致距离与
  固定第一个映射的实际连续模控制。结论适用于所有连续自映射，故当然适用于同胚。

1完整编号对象、1锚主定理、1实际定义、5支持定理；另2私有辅助。后接非编号联合连续性
推论不计为独立对象。未重复 Mathlib 已有函数度量或其点值估计，也未设置额外假设。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。实际隔离1880 jobs构建成功；
4外部验收例包括一致距离最大值的实际取得、真实同胚特例、点对约束及连续模三性质。
verify_sources.py 核固定源与锚，实际重放7公开项目声明公理，另2私有独立同源重放，
均仅标准三公理。Math Workspace prepare/lean verify/capture/build/coverage/dependencies
实际通过：1 matched/current/build-passed、0 unknown；正式书域 book-point-set-topology，
chapter=16901、issueCount=0，独立prepare零错误警告。无另外依赖标注，依赖比较1 unavailable
并非构建失败。只保留本地验证成果，不修改教材、前批、共享入口或受限范围。
