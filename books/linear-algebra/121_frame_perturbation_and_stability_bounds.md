# 第一百二十一章　框架的扰动与稳定性

在有限维空间中，生成向量发生小幅度变化时，原本的框架可能仍然能够生成整个空间，但它的分析与恢复精度会发生变化。仅知道向量数没有改变并不够，因为它们的方向可能接近线性相关。我们希望有可计算的扰动条件，保证改变后的系统仍是框架，同时把新的分析下界、上界和对偶变化控制住。本章将这些问题归结为合成矩阵在算子范数下的差异，并考察一个在最坏情况下恰能使框架失效的扰动距离。

## 121.1 框架界的扰动估计

设 $F\in\mathbb C^{n\times m}$ 是框架合成矩阵，其中 $1\le n\le m$。记原框架的最优下上界为 $A,B$，即 $A=\lambda_{\min}(FF^*)>0$ 与 $B=\lambda_{\max}(FF^*)$。给定另一个同大小矩阵 $\widetilde F=F+E$，令
$$
\varepsilon=\|E\|_2=\|E^*\|_2,
$$
其中范数为欧氏向量范数诱导的算子范数。

**定理 121.1。** 如果 $\varepsilon<\sqrt A$，则 $\widetilde F$ 的列向量仍是框架，而且合法的框架界为
$$
\widetilde A_0=(\sqrt A-\varepsilon)^2,\qquad
\widetilde B_0=(\sqrt B+\varepsilon)^2.
\tag{121.1}
$$
其中 $\widetilde A_0,\widetilde B_0$ 不必为新框架的最优界。

**证明。** 对每个 $x\in\mathbb C^n$，由原框架不等式
$$
\sqrt A\|x\|\le\|F^*x\|\le\sqrt B\|x\|.
$$
三角不等式及逆三角不等式给出
$$
\begin{aligned}
\|\widetilde F^*x\|
&\le \|F^*x\|+\|E^*x\|
\le(\sqrt B+\varepsilon)\|x\|,\\
\|\widetilde F^*x\|
&\ge \|F^*x\|-\|E^*x\|
\ge(\sqrt A-\varepsilon)\|x\|.
\end{aligned}
$$
当 $\varepsilon<\sqrt A$ 时后一系数严格为正，可以平方两条不等式，得到 (121.1) 对所有 $x$ 成立。因此新矩阵满足框架定义。$\square$

若逐个向量比较，记 $E$ 的列为 $e_j=\widetilde f_j-f_j$，则也有
$$
\varepsilon^2\le\|E\|_F^2=\sum_{j=1}^m\|\widetilde f_j-f_j\|^2.
$$
所以右侧小于 $A$ 是一个不需要额外计算算子范数的充分条件，不过它可能比原条件更强。

## 121.2 到非框架的精确距离

**定理 121.2。** 在同大小矩阵空间中，以算子范数度量，框架合成矩阵 $F$ 到所有不再构成框架的合成矩阵的距离恰为 $\sqrt A$，而且此距离可由一个秩一扰动达到。

**证明。** 设 $\widetilde F$ 不是框架。由定理 121.1 的逆否命题，$\|\widetilde F-F\|_2\ge\sqrt A$，所以距离至少为 $\sqrt A$。

为构造恰好达到的矩阵，取 $S=FF^*$ 的最小特征值 $A$ 的单位特征向量 $u$。令 $v=A^{-1/2}F^*u$，则
$$
\|v\|^2=A^{-1}u^*FF^*u=1.
$$
取 $E=-\sqrt A\, uv^*$，它的秩为一，且算子范数恰为 $\sqrt A$（对单位向量 $v$ 达到）。因为 $F^*u=\sqrt A v$，所以
$$
(F+E)^*u=F^*u-\sqrt A\,v u^*u=0.
$$
非零 $u$ 与全部新列向量正交，新系统不生成全空间，故不是框架。这样达到了距离下界。$\square$

该结论表明定理 121.1 的严格小于条件不能一般地换成小于等于。在阈值处可能有框架继续存在，也可能正好失去整个方向；没有更多结构时无法统一保证。

例如 $F=\operatorname{diag}(1,2)$，则 $A=1$。扰动第一列变为零的矩阵差是 $\operatorname{diag}(-1,0)$，算子范数为一；框架失效。若只是把第一列变为 $(1-\delta)e_1$，其中 $0\le\delta<1$，则新的最优下界为 $(1-\delta)^2$，正好达到定理中的下界。

## 121.3 框架算子和典范对偶的变化

仍设 $\varepsilon<\sqrt A$，记 $S=FF^*$、$\widetilde S=\widetilde F\widetilde F^*$，并令 $\alpha=\sqrt A-\varepsilon>0$。展开乘积得到
$$
\widetilde S-S=FE^*+EF^*+EE^*,
$$
由算子范数的次乘性与 $\|F\|_2=\sqrt B$，
$$
\|\widetilde S-S\|_2\le 2\sqrt B\,\varepsilon+\varepsilon^2=:C.
\tag{121.2}
$$
由定理 121.1，$\lambda_{\min}(\widetilde S)\ge\alpha^2$，故 $\|\widetilde S^{-1}\|_2\le\alpha^{-2}$。又有精确逆差恒等式
$$
\widetilde S^{-1}-S^{-1}
=\widetilde S^{-1}(S-\widetilde S)S^{-1}.
$$
于是
$$
\|\widetilde S^{-1}-S^{-1}\|_2
\le \frac{C}{A\alpha^2}.
\tag{121.3}
$$

**命题 121.3。** 原、新典范对偶合成矩阵 $G=S^{-1}F$、$\widetilde G=\widetilde S^{-1}\widetilde F$ 满足
$$
\|\widetilde G-G\|_2
\le \frac{\varepsilon}{\alpha^2}
+\frac{\sqrt B\,C}{A\alpha^2}.
\tag{121.4}
$$

**证明。** 将差分成两部分：
$$
\widetilde G-G
=\widetilde S^{-1}E+(\widetilde S^{-1}-S^{-1})F.
$$
第一项范数不超过 $\alpha^{-2}\varepsilon$，第二项范数由 (121.3) 与 $\|F\|_2=\sqrt B$ 控制，故得 (121.4)。$\square$

该界在扰动趋零时也趋零，因此只要原框架下界固定为正，典范对偶对足够小的扰动连续。不过随着 $\varepsilon$ 接近 $\sqrt A$，分母 $\alpha^2$ 变小，这个界随之变大；在接近失去生成性的系统中，对偶恢复确实可能非常不稳定。

## 习题

<div data-mb-exercise="ch121-ex01">

**121.1** 对 $F=\operatorname{diag}(2,3)$、$E=\operatorname{diag}(-1/2,1/2)$，分别求原框架最优界、扰动范数、定理 121.1 的上下界及新框架的真实最优界，判断是否取等。

</div>

<div data-mb-exercise="ch121-ex02">

**121.2** 对框架合成矩阵 $F=\begin{pmatrix}1&0&1\\0&2&0\end{pmatrix}$，求其到非框架的算子范数距离，显式构造达到这个距离的扰动并验证。

</div>

<div data-mb-exercise="ch121-ex03">

**121.3** 对任意 Parseval 框架，设其 $m$ 个向量分别变化了 $e_j$。若 $\sum_j\|e_j\|^2<1/4$，写出由定理得到的一组常数框架界，说明这个条件为何不依赖维数。

</div>

<div data-mb-exercise="ch121-ex04">

**121.4** 对标量框架 $F=(1)$ 与扰动 $E=(-\delta)$，其中 $0\le\delta<1$，计算原、新典范对偶之差的精确范数，并说明当扰动趋近临界值时出现的现象。

</div>

<div data-mb-exercise="ch121-ex05">

**121.5** 设 $F=I_n$ 而 $E$ 是任意满足 $\|E\|_2\le1/4$ 的方阵。用 (121.4) 求一组与维数无关的典范对偶变化上界，并由逆矩阵恒等式给出本例更紧的上界。

</div>
