# 第一百七十六章　分数幂与对数的算子凹性

第23章利用逆矩阵的反序性及积分表示证明指数介于零与一之间的矩阵幂保持 Löwner 序。上一章建立了逆函数的算子凸性与压缩不等式。本章通过分数幂与矩阵对数的积分表示，证明相应的算子凹性与等距压缩不等式，且不要求矩阵彼此交换。

## 176.1 预解函数的算子凹性

固定实数 $s>0$，对 Hermitian 半正定矩阵 $A$ 定义
$$
h_s(A)=A(sI+A)^{-1}=I-s(sI+A)^{-1}.
$$
由于 $sI+A$ 正定，该函数定义良好。

**命题176.1。** 对半正定矩阵 $A,B$、$0\le t\le1$，
$$
h_s(tA+(1-t)B)\succeq th_s(A)+(1-t)h_s(B).
\tag{176.1}
$$
对任意等距嵌入 $V$（$V^*V=I$），
$$
h_s(V^*AV)\succeq V^*h_s(A)V.
\tag{176.2}
$$
若有 $0\preceq A\preceq B$，则 $h_s(A)\preceq h_s(B)$。

**证明。** 由上一章逆函数算子凸性，应用于 $sI+A$、$sI+B$，可得
$$
(sI+tA+(1-t)B)^{-1}
\preceq t(sI+A)^{-1}+(1-t)(sI+B)^{-1}.
$$
将两边乘以负数 $-s$ 反转 Löwner 序，然后加上 $I$，得到 (176.1)。

对压缩，$V^*(sI+A)V=sI+V^*AV$，由逆压缩不等式，
$$
(sI+V^*AV)^{-1}\preceq V^*(sI+A)^{-1}V.
$$
同样将两边乘以 $-s$ 后加上单位矩阵，由 $V^*IV=I$ 得 (176.2)。

最后若 $A\preceq B$，则 $sI+A\preceq sI+B$。逆矩阵反序得到 $(sI+B)^{-1}\preceq(sI+A)^{-1}$，再乘负系数并加单位矩阵，得到单调性。$\square$

上述证明依赖正定逆矩阵的序性质，不需要 $A,B$ 具有公共正交特征基。

## 176.2 分数幂的算子凹与压缩

回顾第23章的积分公式：对 $A\succeq0$ 与 $0<p<1$，
$$
A^p=c_p\int_0^\infty s^{p-1}h_s(A)\,ds,\qquad
c_p=\left(\int_0^\infty\frac{t^{p-1}}{1+t}\,dt\right)^{-1}>0.
\tag{176.3}
$$
由以下算子范数估计知该谱积分绝对收敛：
$$
\|h_s(A)\|_{\mathrm{op}}\le\min(1,\|A\|_{\mathrm{op}}/s).
$$
因此零点附近的被积函数范数由 $s^{p-1}$ 控制，无穷远处由 $s^{p-2}$ 控制，这两个幂在相应区间都可积。

**定理176.2。** 对 $0<p<1$，函数 $A\mapsto A^p$ 在半正定锥上算子凹且保 Löwner 序，并满足压缩 Jensen 不等式
$$
(V^*AV)^p\succeq V^*A^pV,
\qquad V^*V=I.
\tag{176.4}
$$

**证明。** 对命题176.1中关于参数 $s$ 的各不等式分别乘非负系数 $c_p s^{p-1}$ 并积分。因为每个矩阵差的二次型非负，且相应矩阵积分按范数收敛，极限仍保持半正定序。由 (176.3)，(176.1) 经积分得到
$$
(tA+(1-t)B)^p\succeq tA^p+(1-t)B^p.
$$
(176.2) 经积分得到 (176.4)，其中定矩阵 $V^*,V$ 可与收敛的有限维矩阵积分交换。同样对命题176.1的保序不等式积分，可得 $A^p\preceq B^p$。$\square$

该定理允许矩阵具有零特征值；因为所有预解 $(sI+A)^{-1}$ 仅需 $s>0$，即使 $A$ 奇异也定义良好。对于端点 $p=1$，矩阵函数为线性映射，因而算子凹，且其压缩不等式取等；积分公式不适用于 $p=0$ 极限。

## 176.3 矩阵对数的积分表示

对标量 $a>0$，有
$$
\log a=\int_0^\infty\left(\frac1{1+s}-\frac1{a+s}\right)\,ds.
\tag{176.5}
$$
从0积分到 $R>0$ 可直接计算为
$$
\log(1+R)-\log(a+R)+\log a,
$$
当 $R\to\infty$ 时前两项之差趋于零。

对 Hermitian 正定矩阵 $A$，由谱分解逐个应用 (176.5)，得到按范数收敛的矩阵积分
$$
\log A=\int_0^\infty
\left((1+s)^{-1}I-(A+sI)^{-1}\right)\,ds.
\tag{176.6}
$$
对各正特征值 $a$，相应被积量为 $(a-1)/((1+s)(a+s))$，在 $s=0$ 附近有界，在无穷远为 $O(s^{-2})$。由特征值数目有限，可取这些标量估计的公共上界，得到范数可积性。

**定理176.3。** 矩阵对数在正定锥上算子凹且保序：
$$
\begin{aligned}
\log(tA+(1-t)B)&\succeq t\log A+(1-t)\log B,\\
A\preceq B&\Longrightarrow\log A\preceq\log B.
\end{aligned}
$$
此外对等距嵌入 $V$，
$$
\log(V^*AV)\succeq V^*(\log A)V.
\tag{176.7}
$$

**证明。** 类似于分数幂的证明，对每个 $s\ge0$，利用逆函数算子凸性得到
$$
(tA+(1-t)B+sI)^{-1}
\preceq t(A+sI)^{-1}+(1-t)(B+sI)^{-1}.
$$
两边取负再加 $(1+s)^{-1}I$，得到 (176.6) 被积函数的反向不等式。取积分得到对数算子凹性。若 $A\preceq B$，逆矩阵反序给 $(B+sI)^{-1}\preceq (A+sI)^{-1}$，再取负并加同一被积常量项，得到 $\log A\preceq\log B$。压缩不等式由
$$
(V^*AV+sI)^{-1}\preceq V^*(A+sI)^{-1}V
$$
经同一变换并积分即得。$\square$

取迹可得到第174章对数行列式的凹性，因为正定矩阵满足 $\operatorname{tr}\log A=\sum_i\log\lambda_i(A)=\log\det A$。对数算子凹性蕴含矩阵差半正定，强于相应的标量迹凹性。

## 176.4 多矩阵 Jensen 凹不等式

与上一章一样，令 $V_1,\ldots,V_m$ 从同一有限维空间分别映到各个矩阵 $A_j$ 的作用空间，并满足 $\sum_jV_j^*V_j=I$。把这些矩阵组成分块对角矩阵，并将 $V_j$ 组成块列等距嵌入。应用 (176.4) 或 (176.7)，便得到
$$
\left(\sum_jV_j^*A_jV_j\right)^p
\succeq\sum_j V_j^* A_j^p V_j
\qquad(0<p<1,\ A_j\succeq0)
\tag{176.8}
$$
以及
$$
\log\left(\sum_jV_j^*A_jV_j\right)
\succeq\sum_j V_j^*(\log A_j)V_j
\qquad(A_j\succ0).
\tag{176.9}
$$
当 $A_j$ 均正定时，被压缩的矩阵同样正定，故矩阵对数有定义。一般 $A_j$ 可以具有不同阶数，也不需要彼此交换；上述结论均可由直和空间上的等距压缩导出。

例如 $V_j=\sqrt{w_j}I$、$w_j\ge0$ 且 $\sum_jw_j=1$ 时，即得固定标量权重的矩阵算子凹不等式。在任意单位向量 $x$ 上应用二次型可得到对应的标量比较，这是同一个矩阵序不等式在任意单位向量上的二次型表示。

## 习题

<div data-mb-exercise="ch176-ex01">

**176.1** 对正标量 $a$，直接计算 (176.5) 在区间 $[0,R]$ 上的截断积分并取极限；说明 $a=1$ 时结果为何为零。

</div>

<div data-mb-exercise="ch176-ex02">

**176.2** 取 $A=\operatorname{diag}(1,4)$、$V=(1,1)^{\mathsf T}/\sqrt2$，比较 $(V^*AV)^{1/2}$ 与 $V^*A^{1/2}V$，核对分数幂压缩不等式。

</div>

<div data-mb-exercise="ch176-ex03">

**176.3** 对上一题的 $A,V$，比较 $\log(V^*AV)$ 与 $V^*(\log A)V$，说明严格不等号的来源。

</div>

<div data-mb-exercise="ch176-ex04">

**176.4** 设 $A\succeq0$，证明 $V^*A^pV$ 和 $(V^*AV)^p$ 均有定义，包括 $V^*AV$ 奇异的情形；并构造一个非零奇异矩阵实例验证 (176.4)。

</div>

<div data-mb-exercise="ch176-ex05">

**176.5** 对正定矩阵 $A\preceq B$，用 (176.6) 重新证明 $\operatorname{tr}\log A\le\operatorname{tr}\log B$，并利用 $\operatorname{tr}\log A=\log\det A$ 推出行列式单调性。

</div>
