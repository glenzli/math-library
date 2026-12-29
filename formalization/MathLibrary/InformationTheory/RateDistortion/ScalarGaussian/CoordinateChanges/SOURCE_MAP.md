# 连续率失真的测度模型和坐标变换

来源固定于 Git `37c3c1b29ead8fc126872ee508b73188422f7a03` 的《信息论》第十五章。本批对应第 7–13 行和习题 15.2、15.4 的完整配答。

[任意实值联合律](MeasureModel.lean)定义用自然对数计量的互信息、非负平方损失期望与下确界。[坐标变换](Transformations.lean)核验双射推送的相对熵、实际边缘及失真预算。[常值重建](GaussianConstants.lean)复用 Mathlib 的高斯矩，验证平移和确定重建的最优常数。

- [教材原文](../../../../../../books/information-theory/15_scalar_gaussian_rate_distortion_and_backward_channel.md)
- [配对题解](../../../../../../books/information-theory/SOLUTIONS.md#第十五章)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../../source-anchors/book-information-theory/33-continuous-rate-distortion-coordinate-changes.md)
