# Loeb 测度与超有限网格

把区间均分成越来越细的网格，每张网格的概率都靠数点得到。若一次保留所有有限网格，让它们组成一张超有限网格，计数的标准值能否扩展到真实的可数可加概率？在得到这种概率以后，把每个网格点投到它所接近的实数，就能精确得到单位区间上的 Lebesgue 测度。

## 正文

1. [有限网格的计数怎样跨过可数分割](01_internal_sets_and_counting_premeasure.md)。构造超积集合及其内部集合代数，证明可数有限交性质，并从有限网格的计数得到前测度。
2. [一张超有限网格怎样恢复 Lebesgue 测度](02_loeb_extension_and_lebesgue_pushforward.md)。构造完备 Loeb 概率，证明网格标准部分映射的推前等式和有界内部函数的积分公式。

[习题解答](SOLUTIONS.md)包括计数、内部集合辨认、推前和积分。

## 先修与出处

需要实数完备性、集合代数、概率测度及其积分。自由超滤的存在性取自 Zorn 引理在余有限滤子上的应用，第一章给出由极大真滤子得到自由超滤的论证。第二章使用有限前测度的 Carathéodory 扩张与完备化，即集合代数上的有限前测度在生成的 $\sigma$ 代数上有唯一扩张，再添入零测集合的全部子集。对此先修的完整论证见《测度与积分》第五十七章 `57_caratheodory_extension_from_algebra_premeasures.md` 与第五十九章 `59_measure_completion_and_products_of_complete_spaces.md`。

Loeb 构造的原始来源为 Peter A. Loeb, *Conversion from nonstandard to standard measure spaces and applications in probability theory*, *Transactions of the American Mathematical Society* 211 (1975), 113–122。本册按 MSC2020 28E05，以有限概率空间的超积直接建立正文所用结论。[原论文](https://doi.org/10.1090/S0002-9947-1975-0390154-8)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
