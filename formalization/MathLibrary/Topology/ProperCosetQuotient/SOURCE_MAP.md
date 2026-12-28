# 《点集拓扑》陪集商的真度量（proper）保持

固定教材对象：第194章命题194.3（第74–87行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格第二轮独立审核193–196章
结果树 `084d74a79e7e64dd80d77ee0eb3a00630ffeca20` 与当前稿整文件逐字一致。
整文件 SHA-256 `c3e8c823667e0acc48c2f17250962aeb28d0b46412de717e33aa9c8eead3ee8f`，
本节标题至命题第72–87行 SHA-256 `009d9652ba2e2077dad1a5d6eb0ca625f3942d6a8158dec3b563c81df69fb686`，
完整命题74–87行 SHA-256 `e27bd0b63ed2cf5e0b80d3bdfc9410d30ba9bef0b43d161ce14aeb924f0baf91`。
[精确来源索引](SOURCE_INDEX.jsonl)；[稳定锚 h-7dc9424d5a223757](../../../source-anchors/book-point-set-topology/19403-proper-coset-quotient.md)。

## 完整数学语义

[Lean模块](../ProperCosetQuotient.lean) 直接复用真实
[194.1陪集商度量](../BiinvariantCosetMetric.lean)，依赖实际 SHA-256
`7e835c1d1418d748a896bf38a7b9ddd906c3e8fd8ee541f2bd14c6215bc0a5c8`；
依赖及其书域页逐字核验，不修改旧文件。

* `exists_nearest_representative`：实际左陪集为原闭子群左平移的像，闭且非空。
  由194.1实际严格逼近判据证明商距离等于真实点到此集合的 infDist。
  直接复用Mathlib已有 `IsClosed.exists_infDist_eq_dist`，真正 ProperSpace
  条件下最小距离的代表确实存在。并未假设最小值取得。
* `closedBall_eq_image`：利用此实际最小值给真实商闭球精确等于原闭球商像，
  反向使用实际投影距离不超过原距离。适用于所有实半径，包括负半径时两边为空。
* `quotient_proper`：既有原群闭球紧、实际商映射连续，上一等式给任真实商闭球紧，
  构造实际 ProperSpace 属性。

只要求原群右不变度量即可得这些结论，原文双不变假设足够；无额外正规性条件。
完整1编号对象，3绑定公开定理；未作额外前文完备性194.2的独立计数。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离真实1650 jobs构建（包括固定194.1依赖），4外部实义例验证实际sInf取得、闭球像、
真正ProperSpace 与所有闭球紧。verify_sources.py 实际固定源、源锚及3声明公理重放，
均仅标准三公理。Math Workspace prepare/lean verify/capture/build/coverage/dependencies
通过，联合2 matched/current/build-passed、10锚声明、0 unknown；新正式书域
book-point-set-topology、chapter=19403。联合19401和19403时仅有缺19402的
真实 chapter-gap 一条警告（新页 issueCount=1，零错误）；独立扫描19403
issueCount=0、零错误警告。组合验证保留真实依赖，不隐瞒编号缺口。
依赖比较2 unavailable（无另注Markdown依赖），不是内核失败。
仅保留本地验证成果，无旧/共享/受限范围改动，不提交推送。
