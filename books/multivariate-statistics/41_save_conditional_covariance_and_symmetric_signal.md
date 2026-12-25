# 第四十一章　正负的作用互相抵消时，条件散布还能告诉我们什么

上一章遇到了一种很简单的失败：如果响应只看一个投影的平方，正负样本在每个响应组里正好抵消，组中心与全局中心一样，分片逆回归会给出零矩阵。但这些组并不完全相同，有的组在那条方向上展开得很宽，有的组却收得很窄。本章改用条件协方差与整体单位协方差的差，并在平均前先平方，以免“变宽”和“变窄”又彼此抵消。接着，我们计算一个白化但非高斯的例子，看看这种二阶办法的保证究竟依赖哪些结构。

## 41.1　比较每个响应组的条件协方差

仍设 $X\sim\mathcal N_d(0,I)$、$U=B^\top X$、$Y\perp X\mid U$。令 $V=(I-BB^\top)X$。上一章已知 $V$ 独立于 $(U,Y)$，协方差为 $I-BB^\top$。因此

$$
\operatorname{Cov}(X\mid Y)
=B\operatorname{Cov}(U\mid Y)B^\top+I-BB^\top.
$$

令 $H(Y)=I_k-\operatorname{Cov}(U\mid Y)$。则 $I_d-\operatorname{Cov}(X\mid Y)=BH(Y)B^\top$。SAVE（分片平均方差估计）在总体的建模思想是使用

$$
M_{\rm SAVE}=\mathbb E[(I_d-\operatorname{Cov}(X\mid Y))^2]
   = B\mathbb E[H(Y)^2]B^\top.
$$

矩阵平方为通常乘法，不是逐格平方。由于 $H$ 对称，$v^\top\mathbb E[H(Y)^2]v=\mathbb E\|H(Y)v\|^2$，所以该矩阵的值域包含于 $\operatorname{col}(B)$，且恰好找齐整个空间，当且仅当不存在一个非零 $v$ 让 $H(Y)v=0$ 几乎处处。高斯的有限四阶矩保证这里的平方矩阵可积（用条件 Jensen 即可）。实施分片时，用分片标签 $S$ 替代 $Y$；$V$ 仍独立于 $(U,S)$，同一框架适用。然而过粗的分片也可能让条件散布几乎没有差别。

**例。** 取一维有效方向 $U=b^\top X$，$Y=U^2$。由上章 $\mathbb E[U\mid Y]=0$，故 $\operatorname{Var}(U\mid Y)=Y$。标准正态平方的均值为 1、方差为 2，因此

$$
M_{\rm SAVE}=\mathbb E(1-Y)^2\,bb^\top=2bb^\top.
$$

这里若不平方，只平均 $I_d-\operatorname{Cov}(X\mid Y)$，仍得到零：总协方差分解表明原方差等于观察 $Y$ 后的平均条件方差，因为条件均值恒为零。平方后的方法保留了“有的组更宽、有的组更窄”的幅度。

## 41.2　白化不够：圆周例子会捎上一个无关方向

令 $\Theta$ 在 $[0,2\pi)$ 均匀，$X=\sqrt2(\cos\Theta,\sin\Theta)^\top$。这个 $X$ 中心为零、协方差是 $I_2$，但不是高斯。取 $Y=X_1^2$，所以只看 $X_1$ 已经足以确定响应。给定 $Y=y$（除去零概率的端点），两个坐标的正负四种组合等概率，$X_1^2=y$、$X_2^2=2-y$，故

$$
\operatorname{Cov}(X\mid Y=y)=
\begin{pmatrix}
y&0\\
0&2-y
\end{pmatrix}.
$$

第二坐标的方差也会随 $y$ 变化，因为向量长度固定，第一坐标变长时第二坐标只能变短。于是 $[I-\operatorname{Cov}(X\mid Y)]^2=(1-Y)^2I$，且 $\operatorname{Var}(Y)=1/2$，得到 $M_{\rm SAVE}=I_2/2$。它把第二方向也保留了，并不能从这个矩阵辨认出只用 $X_1$ 就够。这不违反上一节，因为正交补上的随机量与 $U$ 根本不独立。使用这种方法时，先检查条件协方差的假设，比只确认样本已白化更重要。

## 41.3　两个方法各自读到什么

SIR 读条件中心的变化，SAVE 读以整体单位协方差为基准的条件散布差。可以同时查看两者：正半定矩阵之和的零空间是两者零空间的交集，因而在共享降维保证的高斯情形，它能留下任一矩阵检测到的方向。但若响应只改变条件分布比前两阶矩更细的成分，这两个矩都可能没信号；不该把它们输出的秩当成一般条件独立性的完备判据。遇到显著的非高斯特征时，也要分开判断“一个方向被这些方法选中”与“它确实是必要的预测方向”。

## 习题

<div data-mb-exercise="ch41-ex01">

若 $Y=\mathbf1\{U>0\}$，$U=b^\top X$，求 $\operatorname{Var}(U\mid Y)$ 和本章的 $M_{\rm SAVE}$，并与上一章的逆回归矩阵比较。

</div>

<div data-mb-exercise="ch41-ex02">

在 $Y=U^2$ 的例子里，证明直接平均 $I-\operatorname{Cov}(X\mid Y)$ 为零，但 SAVE 的唯一非零特征值为 2。

</div>

<div data-mb-exercise="ch41-ex03">

设 $U=(U_1,U_2)$ 是两个独立标准正态方向，令 $Y=(U_1,U_2^2)$。求两个方向坐标中的 $M$ 与 $M_{\rm SAVE}$，说明 SIR 遗漏了哪一个方向。

</div>

<div data-mb-exercise="ch41-ex04">

在圆周反例中，直接用三角函数计算 $\operatorname{Var}(X_1^2)$，并据此求 SAVE 的两个特征值。

</div>

<div data-mb-exercise="ch41-ex05">

令 $\varphi$ 为标准正态密度。取 $0<a<1$，找 $b>1$ 使 $b\varphi(b)=a\varphi(a)$，并令 $Y=\mathbf1\{a<|U|<b\}$。证明该非平凡分类确实依赖 $U$，但逆回归均值和条件方差的两种信号都为零。

</div>
