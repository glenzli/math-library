# 信息论的数学基础

从有限分布的熵出发，研究记录能压到多短、噪声中的消息能传多快，以及辅助观测怎样改变这些界限。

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
17. [每条发送向量都有限能量，高斯噪声下能传多快](17_awgn_capacity_under_codeword_energy.md)
18. [多条高斯信道共用功率时怎样注水](18_parallel_gaussian_channels_and_water_filling.md)
19. [加一点高斯噪声时，微分熵增加多少](19_gaussian_mixture_heat_flow_de_bruijn_and_fisher_projection.md)
20. [独立相加时，熵功率为什么至少相加](20_entropy_power_inequality_and_gaussian_equality.md)
21. [高斯观测多增加一点强度，究竟多知道了什么](21_finite_input_gaussian_observation_i_mmse.md)
22. [后验方差本身怎样随观测强度下降](22_posterior_variance_derivative_and_information_concavity.md)
23. [平方型散度收缩及最大相关谱表](23_chi_square_conditional_expectation_and_maximal_correlation.md)
24. [二元相对熵精确收缩与串并观察](24_binary_kl_contraction_and_serial_parallel_observations.md)
25. [解码的一边知道另一份记录，压缩能省到什么程度](25_lossless_compression_with_decoder_side_information.md)
26. [两份记录各自编码，接收端怎样把它们一起解出来](26_distributed_lossless_source_coding_rate_region.md)
27. [第二十七章　只有解码端知道另一份记录，有损压缩怎样省码率](27_lossy_source_coding_with_decoder_side_information.md)
28. [第二十八章　高斯辅助记录只在解码端，为什么没有额外码率](28_gaussian_decoder_side_information_and_no_rate_loss.md)
29. [第二十九章　发送端知道信道状态，什么时候要把整块状态提前看完](29_state_at_transmitter_causal_strategies_and_binning.md)
30. [第三十章　发送端知道高斯偏置，为什么不必用功率先把它扣掉](30_gaussian_known_transmitter_offset_and_costa_capacity.md)
31. [第三十一章　信源压缩和带噪传输何时可以分开](31_source_channel_separation.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

前六章用到有限概率、对数和有限和。从第七章开始，可并读《概率论与数理统计》的[弱大数定律](https://github.com/glenzli/math-library/blob/main/books/probability-and-statistics/07_weak_law_of_large_numbers.md)，重点是独立和的方差估计和 Chebyshev 不等式。高斯章节还用到连续密度、条件期望与协方差的正交对角化。

第七章从独立信源推进到有限平稳 Markov 信源，说明熵率与典型序列的关系。第八章建立 Kraft 长度条件与前缀平均长度界，区分零错误的可变长编码和错误概率趋零的定长模型。后续可读离散信道编码与连续信息量。

第九章证明 Huffman 合并给最小平均前缀长度。第十章用逐字符算术编码量化区间对齐开销和概率模型失配，并给出未知有限独立分布时的通用码长界。

第十一章从普通有损量化的误差预算推导有限字母率失真与二元精确曲线；第十二章给独立信源块编码的互信息下界和随机模板达到论，区分零失真、平均失真与逐段误差。

第十三章从有限无记忆信道的随机码表、信息密度阈值和 Fano 界证明噪声信道容量；第十四章用最优输出参照表示容量半径，并证明固定超过容量时平均译码成功率趋于零。

读完第十四章后，可接读[第三十一章](31_source_channel_separation.md)，用压缩率与容量判断何时可分别设计压缩和传输。无损部分依赖第七、八章，有损部分还要用第十一、十二章的率失真函数与块编码定理。

第十七、十八章转向实高斯噪声信道：先在逐码字能量与最大错误约束下证明标量容量和强逆，再处理固定维度的并行及有色高斯信道，证明功率注水的实现性。

第十九、二十章从有限高斯混合的热流严格推导 de Bruijn 恒等式及熵功率不等式；第二十一、二十二章在有限支撑标量输入模型中证明 I–MMSE 关系、条件方差平方导数、严格凹性与低噪声端点的熵积分公式。

第二十三章将平方型散度收缩化为条件期望的最大非平凡奇异值，并用支持图及局部相对熵二阶判据解释其意义；第二十四章证明二元对称及擦除观测的精确全局相对熵收缩，区分串联与独立重复观察。

第二十五章用条件自信息给仅解码端持有辅助记录时的有限记录误差上下界；第二十六章用三类候选碰撞推导有限相关信源分别压缩、联合还原的速率区域、可达边界及强逆。

第二十七章把有限源的有损描述与解码端辅助记录结合，证明 Wyner–Ziv 公式并计算二元擦除例。第二十八章证明标量高斯均方损失无额外码率，并补上有限分割重生成保持马尔可夫关系的可达性论证。

第二十九章区分因果状态的 Shannon 策略与整块状态的 Gel’fand–Pinsker 分箱，计算坏单元例。第三十章从高斯测试描述及功率校验证明发送端已知偏置的 Costa 容量。
