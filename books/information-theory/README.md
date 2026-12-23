# 信息论的数学基础

在有限概率空间解释平均不确定性。需要概率、对数和有限和。

当前版本为扩写中的阶段稿。

## 正文

1. [有限分布的熵与条件熵](01_entropy_and_conditioning.md)
2. [互信息与分布相关性](02_mutual_information.md)
3. [熵的链式法则与有限 Markov 关系](03_chain_rules_and_finite_markov_relations.md)
4. [相对熵与 Bernoulli 经验频率](04_relative_entropy_and_empirical_deviations.md)
5. [有限信道与二元擦除容量](05_finite_channel_capacity_binary_erasure.md)
6. [有限信道的数据处理不等式](06_data_processing_for_finite_channels.md)
7. [长记录的主要概率并不摊在所有可能结果上](07_typical_sequences_and_entropy_rate.md)
8. [把一份无噪记录写短，少写的比特从哪里来](08_lossless_source_coding_and_kraft.md)
9. [先合并最少见的两个符号，为什么总是对的](09_huffman_trees_and_weighted_prefix_optimality.md)
10. [不用展开整棵词树，也能逐步缩成一段区间](10_arithmetic_intervals_and_model_mismatch.md)
11. [允许压缩后有一点误差，最少还要保留多少信息](11_finite_source_rate_distortion.md)
12. [整段一起压，为什么真能省到率失真界](12_lossy_block_coding_theorem.md)
13. [传输会丢字，怎样仍让接收方读对整条消息](13_noisy_channel_coding_and_random_codebooks.md)
14. [跑过容量以后，为什么不只是偶尔读错](14_capacity_radius_and_strong_converse.md)
15. [高斯信源允许一点误差时，为什么要把信道反着想](15_scalar_gaussian_rate_distortion_and_backward_channel.md)
16. [多个高斯方向共用一个误差预算，应该让谁先失真](16_vector_gaussian_reverse_water_filling_and_operational_coding.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与《概率论与数理统计》《凸优化》并读，后续只处理普通信源、统计及通信数学。

第七章从独立信源推进到有限平稳 Markov 信源，说明熵率与典型序列的关系。第八章建立 Kraft 长度条件与前缀平均长度界，区分零错误的可变长编码和错误概率趋零的定长模型。后续可读离散信道编码与连续信息量。

第九章证明 Huffman 合并给最小平均前缀长度，第十章用有理概率区间解释逐字符算术编码、格子对齐开销与概率模型失配。

第十一章从普通有损量化的误差预算推导有限字母率失真与二元精确曲线；第十二章给独立信源块编码的互信息下界和随机模板达到论，区分零失真、平均失真与逐段误差。

第十三章从有限无记忆信道的随机码表、信息密度阈值和 Fano 界证明噪声信道容量；第十四章用最优输出参照表示容量半径，并证明固定超过容量时平均译码成功率趋于零。
