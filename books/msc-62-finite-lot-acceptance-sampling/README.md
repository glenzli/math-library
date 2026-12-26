# 有限批次的验收抽样

一批制品只有有限件，随机抽走几件以后，留在批次里的不合格件数就变了。本册直接用不放回的有限模型，计算批次被接收或拒收的风险，并在明确的检查与更换规则下求出厂质量和检查工作量。

## 正文

1. [第一章　怎样用有限样本控制接收与拒收风险](01_exact_operating_characteristic.md)。推导超几何接收概率、两个质量端点的风险控制和整数方案的精确筛选。
2. [第二章　检出并更换以后，交付批还剩多少不合格件](02_rectification_and_outgoing_quality.md)。计算纠正检查下的精确平均出厂质量、最差质量界限与平均检查件数。

[习题解答](SOLUTIONS.md)

## 先修与接续

读者需要组合数、条件概率和期望。有限总体的不放回计数可先读[《抽样调查》第三十三章开头的超几何模型](https://github.com/glenzli/math-library/blob/71a668688442b8105ffc207c4522c23ad12697f4/books/survey-sampling/33_stratified_hypergeometric_total_and_quantile_inversion.md#L5)。本册的样本用来作批次决策，练习中的所有批次都是合成数据。

本册属于 MSC 62P30 的工业统计应用。下一步可研究两阶段抽样、误检，以及在允许的出厂质量下比较不同检查成本。[MSC2020 分类表](https://files.sciengine.com/gridfs/1628689295520825344/MSC2020-MathematicalReviewsandzbMATH.pdf#page=113) · [NIST/SEMATECH，批次验收抽样的基本设置](https://www.itl.nist.gov/div898/handbook/pmc/section2/pmc211.htm) · [NIST/SEMATECH，接收概率曲线及大批近似](https://www.itl.nist.gov/div898/handbook/pmc/section2/pmc222.htm)
