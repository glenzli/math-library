# 正态总体的容限区间

用一组正态样本确定界限，可以要求界限覆盖至少一定比例的总体读数。这个比例是总体内容，以置信度描述由样本算出的界限实现该内容的可靠程度。本册推导未知均值、未知方差下的一侧和双侧精确校准。

## 正文

1. [第一章　怎样保证总体的一定比例低于一个上限](01_one_sided_normal_content.md)。将总体分位点的覆盖化成非中心 Student 分布的分位数，区分容限保证与单次预测。
2. [第二章　怎样校准以样本均值为中心的双侧容限](02_two_sided_normal_content.md)。通过给定样本均值误差后对样本方差积分，得到精确概率、唯一半宽系数和显式界限。

[习题解答](SOLUTIONS.md)

## 先修与接续

读者需要正态分布函数、卡方分布和独立性。[《概率论与数理统计》定理 19.1](https://github.com/glenzli/math-library/blob/33fd5a154739e04815f9168e1e5a7d097d7cfdc9/books/probability-and-statistics/19_exact_normal_confidence_and_prediction.md#L9)给出样本均值和样本方差的独立分解，同章的[命题 19.5](https://github.com/glenzli/math-library/blob/33fd5a154739e04815f9168e1e5a7d097d7cfdc9/books/probability-and-statistics/19_exact_normal_confidence_and_prediction.md#L45)处理下一次读数的边际覆盖。若不指定正态分布，则可从固定次序统计量研究总体内容。[《无分布容限区间》第一章](https://github.com/glenzli/math-library/blob/33fd5a154739e04815f9168e1e5a7d097d7cfdc9/books/msc-62-distribution-free-tolerance-intervals/01_population_content_between_fixed_ranks.md)

本册属于 MSC 62F25 的参数容限与置信域。后续可研究回归中的条件总体内容和同时覆盖若干总体的容限。[MSC2020 分类表](https://files.sciengine.com/gridfs/1628689295520825344/MSC2020-MathematicalReviewsandzbMATH.pdf#page=112) · [NIST/SEMATECH，正态总体的容限区间](https://www.itl.nist.gov/div898/handbook/prc/section2/prc263.htm)
