# 第八十章：只有新单形的边界要接上，里面的点不再另选

只知道一个单纯集合的顶点和边，已经知道了从它们退化出来的所有高维数据。但真正的新三角形不由边自动填出，而应按它的整个边界去贴。上一章的正规形使这个过程可以精确定义：每次添一批非退化单形，只粘它们的低维面，不会误把新添的内部单形识别掉。于是，即使两张三角形贴在完全同样的三条边上，也可以让它们保留为不同的二维数据。

## 80.1 骨架保留的是能从低维生成的数据

固定 $n\ge0$，定义 $\operatorname{sk}_n X$ 为所有正规形源维数不超过 $n$ 的单形；另置 $\operatorname{sk}_{-1}X=\varnothing$。这里不是说骨架在较高维度没有单形；单个顶点也会产生每一维的完全退化单形，而骨架恰好保留由这些低维对象产生的结果。

**命题 80.1。** $\operatorname{sk}_n X\subseteq X$ 是单纯子集，且在维数不超过 $n$ 时与 $X$ 相同。它是由这些低维单形生成的最小单纯子集。

**证明。** 固定正规形 $X(\alpha)y$，其中 $\alpha:[m]\twoheadrightarrow[p]$ 且 $p\le n$。对任意 $\theta:[k]\to[m]$，将 $\alpha\theta$ 分解为 $\iota\sigma$，其中 $\sigma$ 满、$\iota$ 单。因 $\iota$ 的目标为 $[p]$，其中间维数 $q$ 至多为 $p$。作用后得到
$$
X(\theta)X(\alpha)y=X(\sigma)X(\iota)y.
$$
这里 $X(\iota)y$ 在维数 $q$，就算它已经退化，再作正规分解也只会继续降维。故 $\operatorname{sk}_n X$ 对操作封闭。每个维数不超过 $n$ 的单形自然纳入；反之，包含这一层数据的任何单纯子集，必也包含这些元素的所有退化像，从而包含整个 $\operatorname{sk}_n X$。$\square$

## 80.2 每个非退化单形贴上一份代表对象

标准单形写作 $\Delta[n]=\Delta(-,[n])$。其边界 $\partial\Delta[n]$ 由所有非满的保序图 $[m]\to[n]$ 组成，因这些图恰好可经一个真面因式分解。固定非退化 $y\in X_n$，由 Yoneda 得一张 $\Delta[n]\to X$，在维数 $m$ 将 $\alpha:[m]\to[n]$ 送到 $X(\alpha)y$。若 $\alpha$ 非满，这个结果经严格低于 $n$ 的像维数生成，故边界已落在 $\operatorname{sk}_{n-1}X$ 内。记 $N_nX$ 为 $X_n$ 中非退化项的集合。

**定理 80.1（逐层边界贴合）。** 下列交换方块是单纯集合的推出：
$$
\begin{array}{ccc}
\displaystyle\bigsqcup_{y\in N_nX}\partial\Delta[n]&\longrightarrow&\operatorname{sk}_{n-1}X\\
\downarrow&&\downarrow\\
\displaystyle\bigsqcup_{y\in N_nX}\Delta[n]&\longrightarrow&\operatorname{sk}_nX .
\end{array}
$$

**证明。** 余极限在各个维数逐点算。固定维数 $m$ 时，左下按 $y$ 带标签，其元素是保序图 $\alpha:[m]\to[n]$。若 $\alpha$ 非满，它在该份边界里，推出只要求拿它按既定的边界值和旧骨架中的元素识别。若 $\alpha$ 满，它不在边界里，故推出给一份新的独立元素，带完整标签 $(y,\alpha)$。这里之所以没有其他识别，是因为左侧边界到各代表对象的映入逐点单射：每个被粘元素可替换为它在旧骨架中的值，而旧骨架的不同元素并不会借同一个被粘元素彼此合并。

按第 79 章的正规形，$\operatorname{sk}_nX$ 在维数 $m$ 正好由旧骨架及这些带 $n$ 维非退化源、并带满射的正规形组成。不同的 $(y,\alpha)$ 得到不同元素，且不可能已经在旧骨架。因此由实际单形映射给出的比较在每个维数都是双射，是单纯同构。$\square$

一个零维单形的边界为空，故最初一步仅添顶点。若两个不同的非退化二维单形恰有相同的边界，两份代表对象沿同一边界贴上，但它们的恒等保序图对应的两个内部项仍不同。这个逐层推出也是 [Riehl 与 Verity](https://arxiv.org/abs/1304.6871) 论述 Reedy 骨架时的基本计算。

## 80.3 给低维映射就能拼好整个骨架的映射

**命题 80.2。** 给任一单纯集合 $Y$，一个映射 $\operatorname{sk}_nX\to Y$ 等价于在维数至多 $n$ 的完整截断上给 $X_m\to Y_m$ 的自然变换。

**证明。** 限制当然给出截断上的变换。反过来，记给定分量为 $\phi_p$。对正规形 $X(\alpha)y$，其中 $y$ 在维数 $p\le n$，规定其像为 $Y(\alpha)\phi_p(y)$。这也会把任一非正规表示 $X(\sigma)z$（$z$ 在维数 $q\le n$）送到 $Y(\sigma)\phi_q(z)$：将 $z$ 再正规化，比较两种写法只用维数至多 $n$ 间的自然性。现在对任一单纯操作，用命题 80.1 将作用后的单形写成 $X(\sigma)X(\iota)y$；由于 $\iota$ 的两端均低维，在截断上已保自然性，所得映射便与该操作交换。正规形的公式又由每个退化箭头的自然性强制，故延伸唯一。$\square$

## 80.4 练习

<div data-mb-exercise="ct-80-1">

**80.1** 求 $\Delta[d]$ 中维数 $p$ 的非退化单形个数，并解释为何选择有序像子集就够了，不另乘排列数。

</div>

<div data-mb-exercise="ct-80-2">

**80.2** 证明 $\operatorname{sk}_1\Delta[2]=\partial\Delta[2]$。左边是否在维数二为空？区分没有非退化二单形与没有任何二单形。

</div>

<div data-mb-exercise="ct-80-3">

**80.3** 给任意 $X$ 计算 $\operatorname{sk}_0X$ 的每一维数据和全部操作。说明不同顶点的退化像何时可能相等。

</div>

<div data-mb-exercise="ct-80-4">

**80.4** 把两份 $\Delta[2]$ 沿各自 $\partial\Delta[2]$ 逐面粘成 $Z$。求 $Z$ 中非退化二单形的数量，并说明它们的边界是否相同。

</div>

<div data-mb-exercise="ct-80-5">

**80.5** 给 $X$ 的每个顶点指定 $Y$ 的顶点像，每条非退化边指定一条端点吻合的边像。说明怎样得到唯一映射 $\operatorname{sk}_1X\to Y$，以及指定的边像能否退化。

</div>
