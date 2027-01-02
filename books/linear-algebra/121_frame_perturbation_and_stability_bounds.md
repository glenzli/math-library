# 第一百二十一章　有限框架的扰动界与对偶稳定性

有限维框架的向量受到扰动后，其生成性、框架界及恢复算子可能发生变化。向量个数不变并不足以保证生成性。因此须建立保证扰动后框架存在的条件，并估计新的框架界及典范对偶的变化。本章以合成矩阵的算子范数扰动为度量，确定框架到非框架矩阵集合的精确距离。

## 121.1 扰动后的框架界

设 $F\in\mathbb C^{n\times m}$ 是框架合成矩阵，其中 $1\le n\le m$。记原框架的最优下界与上界为 $A,B$，即 $A=\lambda_{\min}(FF^*)>0$ 与 $B=\lambda_{\max}(FF^*)$。设扰动后的同型矩阵 $\widetilde F=F+E$，令
$$
\varepsilon=\|E\|_2=\|E^*\|_2,
$$
其中范数为欧氏向量范数诱导的算子范数。

**定理 121.1（框架扰动界）。** 若 $\varepsilon<\sqrt A$，则 $\widetilde F$ 的列向量仍构成框架，且可取框架界为
$$
\widetilde A_0=(\sqrt A-\varepsilon)^2,\qquad
\widetilde B_0=(\sqrt B+\varepsilon)^2.
\tag{121.1}
$$
其中 $\widetilde A_0,\widetilde B_0$ 不一定是新框架的最优界。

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
当 $\varepsilon<\sqrt A$ 时下界系数严格为正，故可将两式平方，得到对所有 $x$ 成立的框架不等式。因此新矩阵的列向量构成框架。$\square$

若按列度量扰动，记 $E$ 的列为 $e_j=\widetilde f_j-f_j$，则也有
$$
\varepsilon^2\le\|E\|_F^2=\sum_{j=1}^m\|\widetilde f_j-f_j\|^2.
$$
所以右侧小于 $A$ 是一个仅涉及各列扰动范数的充分条件，但通常强于算子范数条件。

## 121.2 到秩亏合成矩阵集合的距离

**定理 121.2（最小秩亏扰动）。** 在同型矩阵空间中，以算子范数度量，框架合成矩阵 $F$ 到非框架合成矩阵集合的距离等于 $\sqrt A$，且此距离由一个秩一扰动达到。

**证明。** 设 $\widetilde F$ 不是框架。由定理 121.1 的逆否命题，$\|\widetilde F-F\|_2\ge\sqrt A$，所以距离至少为 $\sqrt A$。

为证明下界可达，取 $S=FF^*$ 的最小特征值 $A$ 的单位特征向量 $u$。令 $v=A^{-1/2}F^*u$，则
$$
\|v\|^2=A^{-1}u^*FF^*u=1.
$$
取 $E=-\sqrt A\, uv^*$，其秩为一，且算子范数等于 $\sqrt A$（对单位向量 $v$ 达到）。因为 $F^*u=\sqrt A v$，所以
$$
(F+E)^*u=F^*u-\sqrt A\,v u^*u=0.
$$
非零 $u$ 与全部新列向量正交，新向量族不张成全空间，故不是框架。此扰动达到距离下界。$\square$

该结论表明定理 121.1 的严格小于条件一般不能改为小于等于。达到临界扰动范数时，扰动后的向量族可能仍是框架，也可能不再张成全空间；仅由扰动范数不能保证生成性。

例如 $F=\operatorname{diag}(1,2)$，则 $A=1$。使第一列为零的扰动为 $\operatorname{diag}(-1,0)$，算子范数为一；框架失效。而扰动 $\operatorname{diag}(1,0)$ 具有同一算子范数一，却得到满秩矩阵 $\operatorname{diag}(2,2)$，说明临界范数本身不能判别扰动后是否仍为框架。若将第一列改为 $(1-\delta)e_1$，其中 $0\le\delta<1$，则新的最优下界为 $(1-\delta)^2$，达到定理给出的下界。

## 121.3 框架算子及典范对偶的扰动界

仍设 $\varepsilon<\sqrt A$，记 $S=FF^*$、$\widetilde S=\widetilde F\widetilde F^*$，并令 $\alpha=\sqrt A-\varepsilon>0$。展开乘积得到
$$
\widetilde S-S=FE^*+EF^*+EE^*,
$$
由算子范数的次乘性与 $\|F\|_2=\sqrt B$，
$$
\|\widetilde S-S\|_2\le 2\sqrt B\,\varepsilon+\varepsilon^2=:C.
\tag{121.2}
$$
由定理 121.1，$\lambda_{\min}(\widetilde S)\ge\alpha^2$，故 $\|\widetilde S^{-1}\|_2\le\alpha^{-2}$。又有逆矩阵差的恒等式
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

**命题 121.3（典范对偶的扰动估计）。** 原、新典范对偶合成矩阵 $G=S^{-1}F$、$\widetilde G=\widetilde S^{-1}\widetilde F$ 满足
$$
\|\widetilde G-G\|_2
\le \frac{\varepsilon}{\alpha^2}
+\frac{\sqrt B\,C}{A\alpha^2}.
\tag{121.4}
$$

**证明。** 将差表示为：
$$
\widetilde G-G
=\widetilde S^{-1}E+(\widetilde S^{-1}-S^{-1})F.
$$
第一项范数不超过 $\alpha^{-2}\varepsilon$，第二项范数利用 (121.3) 与 $\|F\|_2=\sqrt B$ 估计，故得 (121.4)。$\square$

当扰动范数趋零时，该上界亦趋零，因此典范对偶映射在给定框架处连续。当 $\varepsilon$ 接近 $\sqrt A$，分母 $\alpha^2$ 趋于零，上界可能增大；接近非满秩矩阵时，典范对偶的范数可能无界增长。

## 习题

<div data-mb-exercise="ch121-ex01">

**121.1** 对 $F=\operatorname{diag}(2,3)$、$E=\operatorname{diag}(-1/2,1/2)$，分别求原框架最优界、扰动范数、定理 121.1 的上下界及新框架的最优界，判断两端估计是否达到等号。

</div>

<div data-mb-exercise="ch121-ex02">

**121.2** 对框架合成矩阵 $F=\begin{pmatrix}1&0&1\\0&2&0\end{pmatrix}$，求其到非框架的算子范数距离，显式构造达到这个距离的扰动并验证。

</div>

<div data-mb-exercise="ch121-ex03">

**121.3** 对任意 Parseval 框架，设其 $m$ 个向量分别变化了 $e_j$。若 $\sum_j\|e_j\|^2<1/4$，写出由定理得到的一组常数框架界，说明这个条件为何不依赖维数。

</div>

<div data-mb-exercise="ch121-ex04">

**121.4** 对标量框架 $F=(1)$ 与扰动 $E=(-\delta)$，其中 $0\le\delta<1$，计算扰动前后典范对偶之差的算子范数，并说明该范数在扰动趋近临界值时的极限。

</div>

<div data-mb-exercise="ch121-ex05">

**121.5** 设 $F=I_n$ 而 $E$ 是任意满足 $\|E\|_2\le1/4$ 的方阵。用 (121.4) 求一组与维数无关的典范对偶变化上界，并由逆矩阵恒等式给出本例更紧的上界。

</div>
