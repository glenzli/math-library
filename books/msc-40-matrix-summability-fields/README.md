# 矩阵求和法的比较与收敛域

两个求和法都能保留通常极限，但它们能否处理同一批不收敛的输入？即使收敛域相同，赋予输入的值也未必相同。把一种带权平均写成另一种平均的有限线性组合，可以直接检验前一个问题；把整个收敛域赋予一个范数，则能看清后一种差别来自哪里。

先修为数列与绝对收敛级数、三角矩阵的递推求逆、Banach 空间及一致有界原理。[《求和方法与 Tauber 定理》第一章](https://github.com/glenzli/math-library/blob/main/books/msc-40-summability-and-tauberian-theorems/01_regular_matrix_methods.md)给出本册调用的标量矩阵正则性判据；本册不重复构造二重级数的正则收敛或强 Cesàro 平均。一致有界原理的证明可查[《泛函分析》第七章定理 7.5](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/07_baire_category_and_uniform_boundedness.md)。

## 正文

1. [怎样比较两套倒序权重](01_norlund_comparison_and_inclusion.md)。由有限卷积得到 Nörlund 比较矩阵，证明保持求和值的充要条件，再用精确算例区分严格包含和带符号比较下的等价。
2. [收敛域相同，求和值仍可不同](02_banach_summability_fields_and_values.md)。通过三角逆构造收敛域的完备范数，计算域包含时的极限泛函，并构造两个正规正则方法的反例。
3. [为什么不能让全部有界序列都有求和值](03_bounded_inputs_and_row_convergence.md)。用移动的有限块证明矩阵作用于全部有界输入的收敛判据，指出正则性在这个更大输入空间上的限制。

[习题解答](SOLUTIONS.md)

第一章属于 MSC2020 的包含与等价定理（40D25），第二章涉及收敛域结构（40D09）和泛函分析方法（40H05），第三章涉及有界输入域（40D20，40H05）。[MSC2020 分类表](https://msc2020.org/MSC_2020.pdf#page=110)

本书按 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 授权。
