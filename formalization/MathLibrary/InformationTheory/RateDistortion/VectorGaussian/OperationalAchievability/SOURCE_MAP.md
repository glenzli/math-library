# 高斯向量块码的可达性

来源固定于 Git `37c3c1b29ead8fc126872ee508b73188422f7a03` 的《信息论》第十六章定理 16.2。

[平方均值量化](SquareQuantization.lean) 使用简单函数在二次均值下逼近信源和试验重建。[有限联合律](QuantizedInformation.lean) 核验量化的数据处理与 bit 到 nat 的换算。[有限码的提升](FiniteApproximation.lean) 复用第十二章的有限字母可达性并控制原空间的失真。[高斯可达性](GaussianAchievability.lean) 将结果应用到任意正迹半正定协方差的高斯向量，给出所有充分长块的确定性码。

- [教材原文](../../../../../../books/information-theory/16_vector_gaussian_reverse_water_filling_and_operational_coding.md)
- [已核验的有限字母可达性](../../../BlockCoding/RandomCoding/Achievability.lean)
- [逐对象来源索引](SOURCE_INDEX.jsonl)
- [稳定锚页](../../../../../source-anchors/book-information-theory/42-vector-gaussian-operational-achievability.md)
