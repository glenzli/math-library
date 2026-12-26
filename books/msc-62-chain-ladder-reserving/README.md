# 链梯法与赔款发展三角形

较早事故年度的赔款已经发展了几个阶段，较近年度通常只记录了最初几格。链梯法用同一发展年龄上已经配对的记录估计增长，再沿各行预测后续赔款。本册用合成三角形推导点预测和麦克模型的一步预测误差。

## 正文

1. [第一章　从赔款发展三角形估计尚未支付的金额](01_development_triangle_and_chain_ladder.md)。辨认事故年度、发展年龄和日历对角线，从成对累计金额推导发展因子并填补三角形外的格子。
2. [第二章　一步预测会出现多大的误差](02_mack_one_step_prediction_error.md)。在明确的年龄历史条件下求发展因子的方差、加权残差方差与一步预测均方误差，处理零暴露和只有一对有效数据的情形。

[习题解答](SOLUTIONS.md)

## 先修与接续

读者需要加权平均、条件期望和方差。可先读[《概率论与数理统计》关于联合、边缘与条件分布的章节](https://github.com/glenzli/math-library/blob/fe4e5ff4866d03bacbcb7680db1eba3b1a9b16ca/books/probability-and-statistics/04_joint_distributions_and_conditioning.md)。第一章的数据是累计已付金额，因此三角形内的未观察格与累计零值有不同的含义。

本册属于 MSC 62P05 的精算统计应用。进一步的问题包括多个发展阶段的联合误差、末列之后仍未结束的赔付，以及事故年度之间的依赖。[MSC2020 分类表](https://files.sciengine.com/gridfs/1628689295520825344/MSC2020-MathematicalReviewsandzbMATH.pdf#page=113) · [Mack（1993），Distribution-Free Calculation of the Standard Error of Chain Ladder Reserve Estimates](https://www.cambridge.org/core/journals/astin-bulletin-journal-of-the-iaa/article/distributionfree-calculation-of-the-standard-error-of-chain-ladder-reserve-estimates/E8D207F9A4DCE30300A76780FE510437)
