# 第二百三十六章　二值乘积计数能量的尖锐对数 Sobolev 不等式

第 234 章通过直接四次矩估计，得到了二值噪声在二至四范数之间的尖锐超收缩参数。为了理解这一结果为何可以推广到其他范数指数，本章先证明计数生成算子的对数 Sobolev 不等式。其单坐标版本可以通过一个明确的实变量导数比较来证明；在乘积空间上，使用熵的条件分解和 Hilbert 空间逆三角不等式进行逐维张量化。最后把有限坐标结果延拓至可数无限乘积的整个平方能量定义域，并由小扰动计算说明常数正好最佳。这个熵与能量的定量关系将成为下一章微分超收缩证明的核心。

## 236.1　熵和坐标能量

设 $(X,\mu)=(\{0,1\}^G,(\tfrac12,\tfrac12)^{\otimes G})$ 为非空可数二值均匀乘积空间。对非负可积函数 $F$ 定义熵
$$
\operatorname{Ent}_\mu(F)
=\int_X F\log\left(\frac{F}{\int_X F\,d\mu}\right)d\mu .
\tag{236.1}
$$
约定 $0\log0=0$；若 $F=0$ 几乎处处，定义熵为零；若正部分积分发散则允许值 $+\infty$。当 $m=\int F>0$，置 $r=F/m$，可等价写为 $m\int (r\log r-r+1)\,d\mu$。函数 $r\log r-r+1$ 非负（其最小值在 $r=1$），所以该表达式说明熵定义明确且非负。

在 Walsh 正交基 $(w_S)$ 下，计数生成算子 $\mathsf Nw_S=|S|w_S$，其能量为
$$
\mathcal E_{\mathsf N}(f)=\sum_S |S|\,|\widehat f(S)|^2,\qquad
\widehat f(S)=\langle w_S,f\rangle_{L^2(\mu)},
\tag{236.2}
$$
允许值为无穷。令 $\mathsf P_h$ 为仅对第 $h$ 坐标平均的条件期望，其他坐标保持不变。

**命题 236.1（单坐标能量表示）。** 对任意 $f\in L^2(X,\mu)$，
$$
\mathcal E_{\mathsf N}(f)=\sum_{h\in G}\|f-\mathsf P_h f\|_2^2.
\tag{236.3}
$$
单坐标项也可写为
$$
\|f-\mathsf P_h f\|_2^2
=\frac14\int|f(x_{-h},0)-f(x_{-h},1)|^2\,d\mu_{-h}(x_{-h}),
\tag{236.4}
$$
其中 $x_{-h}$ 汇集其余所有坐标。

**证明。** 对 Walsh 函数，若 $h\notin S$，则 $\mathsf P_h w_S=w_S$；若 $h\in S$，由于此符号均值零，$\mathsf P_h w_S=0$。故由平方正交性，
$$
\|f-\mathsf P_h f\|_2^2
=\sum_{S:h\in S}|\widehat f(S)|^2.
$$
对 $h$ 求和，各非负项可任意交换次序（所有集合均可数），每个 $S$ 被计数 $|S|$ 次，得 (236.3)。另一方面对固定其他坐标，$f-\mathsf P_h f$ 的两个取值恰为 $\tfrac12(f_0-f_1)$ 和 $\tfrac12(f_1-f_0)$，均匀平方平均给 $\tfrac14|f_0-f_1|^2$，再对其他坐标积分得 (236.4)。证毕。

## 236.2　单二值坐标的熵与能量不等式

**引理 236.2（尖锐两点对数 Sobolev 不等式）。** 单个二值均匀坐标上的任意复函数 $f$ 满足
$$
\operatorname{Ent}_\mu(|f|^2)\le2\|f-\mathsf P f\|_2^2,
\tag{236.5}
$$
其中 $\mathsf P f=\int f\,d\mu$。常数二最佳。

**证明。** 写 $f$ 两点取值 $a,b\in\mathbb C$。由 $||a|-|b||\le|a-b|$，把 $a,b$ 替换为非负实模不改变熵，却只可能减小右边，所以只需证明非负实情形。零函数显然，其余令 $m=(a^2+b^2)/2>0$、$p=a^2/(2m)$、$q=b^2/(2m)$，则 $p+q=1$，且
$$
\operatorname{Ent}_\mu(f^2)=m(p\log(2p)+q\log(2q)),\qquad
2\|f-\mathsf P f\|_2^2=\frac{(a-b)^2}{2}=m(1-2\sqrt{pq}).
$$
因此要证
$$
p\log(2p)+q\log(2q)\le1-2\sqrt{pq}.
$$
两侧均关于 $p,q$ 对称，取 $s=|p-q|\in[0,1]$。定义
$$
L(s)=\frac12\big((1+s)\log(1+s)+(1-s)\log(1-s)\big),
\qquad R(s)=1-\sqrt{1-s^2}.
$$
由 $p,q=(1\pm s)/2$ 可知所需不等式恰为 $L(s)\le R(s)$。二者在零都为零，在 $0<s<1$，
$$
L'(s)=\tfrac12\log\frac{1+s}{1-s},\qquad R'(s)=\frac{s}{\sqrt{1-s^2}}.
$$
进一步 $L''(s)=(1-s^2)^{-1}$，而 $R''(s)=(1-s^2)^{-3/2}\ge L''(s)$。由于 $L'(0)=R'(0)=0$，依次积分两次得 $L(s)\le R(s)$，再由连续性延伸到 $s=1$（$0\log0$ 按连续性处理）。故 (236.5) 成立。

为检验常数，取均匀符号 $\varepsilon$，令 $f_t=1+t\varepsilon$，$0<t<1$。其能量为 $t^2$；上述归一化中 $m=1+t^2$、$s=2t/(1+t^2)$。由 $L(0)=L'(0)=0$ 及 $L''(0)=1$，有 $L(s)=s^2/2+o(s^2)$ 当 $s\to0$。因此熵为
$$
(1+t^2)L(2t/(1+t^2))=2t^2+o(t^2),
$$
其与能量之比趋二。任何严格小于二的常数都会在充分小 $t$ 上失败，所以最优。证毕。

## 236.3　有限乘积的张量化

首先给出熵的分解恒等式。设有限乘积拆成两个概率块，变量为 $(x,y)$，非负函数为 $F(x,y)$，令 $R(x)=\int F(x,y)\,d\mu_y(y)$。则
$$
\operatorname{Ent}_{x,y}(F)
=\int\operatorname{Ent}_y(F(x,\cdot))\,d\mu_x(x)
+\operatorname{Ent}_x(R).
\tag{236.6}
$$
在有限空间中，只需将 $F\log(F/\int F)$ 展开为 $F\log(F/R(x))+F\log(R(x)/\int R)$ 再依次求和；若 $R(x)=0$，则该纤维上 $F=0$，相应项为零。

**定理 236.3（有限乘积的对数 Sobolev 不等式）。** 对任意 $n\ge1$，二值均匀 $n$ 维概率空间中的复函数 $f$ 满足
$$
\operatorname{Ent}_\mu(|f|^2)\le2\mathcal E_{\mathsf N}(f).
\tag{236.7}
$$

**证明。** 对 $n$ 归纳。$n=1$ 为引理 236.2。假设对前 $n-1$ 个坐标成立，令 $y$ 为最后一个二值坐标，$x$ 为前 $n-1$ 坐标。置 $a(x)=\left(\int |f(x,y)|^2\,d\mu_y\right)^{1/2}$。在 (236.6) 中取 $F=|f|^2$，得到
$$
\operatorname{Ent}_{x,y}(|f|^2)
=\int\operatorname{Ent}_y(|f(x,\cdot)|^2)\,d\mu_x
+\operatorname{Ent}_x(a^2).
$$
首项由单坐标不等式控制为至多 $2\|f-\mathsf P_y f\|_2^2$（先对 $y$ 用两点不等式，再对 $x$ 积分）。次项用归纳假设控制为 $2\sum_{h\ne y}\|a-\mathsf P_h a\|_{L^2(\mu_x)}^2$。

对于前坐标 $h$，固定这些坐标中的其余位置，记取值零与一时对应的 $y$-纤维函数为 $f_0,f_1$。相应标量 $a_0,a_1$ 是纤维平方范数，由 Hilbert 空间逆三角不等式，
$$
|a_0-a_1|^2\le\int|f_0(y)-f_1(y)|^2\,d\mu_y(y).
$$
乘 $1/4$ 并对其他前坐标积分，利用 (236.4)，得到
$$
\|a-\mathsf P_h a\|_{L^2(\mu_x)}^2
\le\|f-\mathsf P_h f\|_{L^2(\mu)}^2.
$$
将所有前坐标能量及最后坐标能量相加，由命题 236.1 恰得到 $\operatorname{Ent}_\mu(|f|^2)\le2\sum_h\|f-\mathsf P_h f\|_2^2=2\mathcal E_{\mathsf N}(f)$，归纳完成。证毕。

这个张量化证明利用纤维平方范数的收缩性质，并不要求 $f$ 自身为乘积形式。

## 236.4　无限乘积的能量域和最优常数

**定理 236.4（无限二值乘积的尖锐对数 Sobolev 不等式）。** 对非空可数坐标集 $G$ 及任意 $f\in L^2(X,\mu)$，
$$
\operatorname{Ent}_\mu(|f|^2)\le2\mathcal E_{\mathsf N}(f)
\tag{236.8}
$$
（允许右边为无穷）。常数二最佳。

**证明。** 有限坐标情形已证，设 $G$ 无限可数。若能量无穷则不等式在扩展值意义下成立，故假设 $\mathcal E_{\mathsf N}(f)<\infty$。取递增穷尽的有限坐标集合 $D_n$，令 $f_n$ 为关于这些坐标的条件期望，即 Walsh 展开中只保留 $S\subseteq D_n$ 的项。由正交基的完备性，这些有限坐标函数在 $L^2$ 中趋向 $f$，并且 $\mathcal E_{\mathsf N}(f_n)\le\mathcal E_{\mathsf N}(f)$。因此定理 236.3 给
$$
\operatorname{Ent}_\mu(|f_n|^2)\le2\mathcal E_{\mathsf N}(f).
$$

若 $f=0$，结论显然；否则 $m=\|f\|_2^2>0$，且 $m_n=\|f_n\|_2^2\to m$，最终 $m_n>0$。选取子序列 $f_{n_j}$ 几乎处处趋向 $f$（由 $L^2$ 收敛的标准子序列原理，例如取平方误差足够快收敛使 Markov 界的坏集测度可和）。于是 $r_j=|f_{n_j}|^2/m_{n_j}$ 几乎处处趋向 $r=|f|^2/m$，并且这些函数各自积分为一。用非负连续函数 $\phi(s)=s\log s-s+1$（$s=0$ 按连续取值），由 Fatou 引理，
$$
\int\phi(r)\,d\mu\le\liminf_j\int\phi(r_j)\,d\mu
\le\frac{2\mathcal E_{\mathsf N}(f)}{m}.
$$
最后一界由前面对 $f_{n_j}$ 的熵估计，除以正数 $m_{n_j}$ 再取极限得到。乘以 $m$ 即得 (236.8)。最优性仍由仅依赖一个固定坐标的 $1+t\varepsilon$ 小扰动得到，因为其他坐标不贡献能量。证毕。

这条不等式约束的是整个函数的平方密度熵与坐标能量之间的关系，并且常数不随坐标数增加。下一章将用这些量控制 Markov 半群在随时间改变的范数指数下的导数。

## 习题

[查看本章题解](SOLUTIONS.md#第二百三十六章)

<div data-mb-exercise="ch236-ex01">

**练习 236.1（单坐标的能量和熵）。** 二值均匀空间中，令 $f$ 的两点取值为 $0,\sqrt2$。计算 $\operatorname{Ent}_\mu(f^2)$、$\|f-\mathsf P f\|_2^2$，验证 (236.5)。

</div>

<div data-mb-exercise="ch236-ex02">

**练习 236.2（双坐标 Walsh 能量）。** 取 $h\ne k$，$f=2w_{\{h\}}+w_{\{h,k\}}$。分别计算 $\|f-\mathsf P_h f\|_2^2$、$\|f-\mathsf P_k f\|_2^2$，再与 (236.2) 的总能量核对。

</div>

<div data-mb-exercise="ch236-ex03">

**练习 236.3（独立乘积熵）。** 若 $F(x,y)=F_1(x)F_2(y)$ 且两者非负、各自积分为一，证明 $\operatorname{Ent}_{x,y}(F)=\operatorname{Ent}_x(F_1)+\operatorname{Ent}_y(F_2)$（假设熵有限）。

</div>

<div data-mb-exercise="ch236-ex04">

**练习 236.4（归一化常数的标量性质）。** 在概率空间上，若 $F\ge0$、$\int F>0$ 且 $c>0$，证明 $\operatorname{Ent}_\mu(cF)=c\operatorname{Ent}_\mu(F)$。

</div>

<div data-mb-exercise="ch236-ex05">

**练习 236.5（小扰动的最佳常数检验）。** 对单坐标符号 $\varepsilon$ 取 $f_t=1+t\varepsilon$（$0<t<1$）。求 $m=\|f_t\|_2^2$、能量和归一化概率差绝对值 $|p-q|$，并利用 $L(s)=s^2/2+o(s^2)$ 计算熵与能量之比的极限。

</div>
