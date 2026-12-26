# 局部紧阿贝尔群上的调和分析

在直线上可以连续调节傅里叶频率，在圆周上则只能取整数频率。把空间改成一串相容的二进制余数时，频率会随有限商逐层出现。通过这三个模型，本册依次构造平移不变的积分、辨认连续特征标，并证明有限层傅里叶展开如何恢复一个平方可积函数。

## 正文

1. [换一个原点以后怎样积分](01_translation_invariance_and_haar_measure.md)。证明 Haar 测度的尺度唯一性，并构造紧度量阿贝尔群的 Haar 概率测度。
2. [平移可以被哪些频率辨认](02_character_duals_and_subgroup_annihilators.md)。计算直线、整数、圆周及有限直积的对偶群，用零化子精确刻画商群的频率。
3. [用越来越细的有限商读出傅里叶系数](03_fourier_analysis_on_binary_inverse_limits.md)。建立卷积与变换的关系，从有限正交和证明二进余数逆极限群上的反演与 Plancherel 等式。

每章五道习题，见[习题解答](SOLUTIONS.md)。

## 先修与出处

读者需要基本拓扑群运算、紧性及 Borel 积分。第一章用局部紧 Hausdorff 空间中开集内的紧支连续截断，可由紧 Hausdorff 空间的 Urysohn 引理得到。另用《测度与积分》第十三章定理 13.6，把紧度量空间上的正线性泛函表示为正则 Borel 测度。第三章用同章推论 13.3，即连续函数在有限 Borel 测度的 $L^2$ 中稠密。所涉章节为 ‘13_radon_measures_and_riesz_markov.md’。卷积中的交换积分用该书第七、八章的 Tonelli 与 Fubini 定理。

本册的分类涉及群上的测度、阿贝尔群上的傅里叶变换、特征标群以及特定阿贝尔群的调和分析，对应 MSC2020 的 43A05、43A25、43A40 与 43A70。[MSC2020 分类表](https://msc2020.org/MSC_2020.pdf#page=114)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
